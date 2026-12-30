"""Recover the matching published proof sources without invoking a solver."""
import argparse, hashlib, json
from pathlib import Path
from zipfile import ZipFile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_zip(path, prefix):
    with ZipFile(path) as archive:
        names = [name for name in archive.namelist() if name.startswith(prefix)
                 and not name.endswith('/')]
        assert len(set(names)) == len(names)
        pieces = {name[len(prefix):]: archive.read(name) for name in names}
    assert all(not Path(k).is_absolute() and '..' not in Path(k).parts for k in pieces)
    if 'SHA256SUMS' in pieces:
        for rec in pieces['SHA256SUMS'].decode().splitlines():
            h, k = rec.split('  ', 1)
            assert sha(pieces[k]) == h, k
    return pieces


def lean(table, prefix=''):
    return {k[len(prefix):]: v for k, v in table.items() if k.startswith(prefix) and k.endswith('.lean')}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('original', type=Path)
    p.add_argument('stress', type=Path)
    p.add_argument('enlarged', type=Path)
    p.add_argument('--dst', type=Path, default=Path('formal'))
    a = p.parse_args()
    assert __debug__ and not a.dst.exists()
    prefix = 'bicuboid-companion/'
    bridge = read_zip(a.original, prefix + 'bicuboid-bridge/')
    bounded = read_zip(a.original, prefix + 'convex-bicuboid-joint-496-trident/')
    plain = read_zip(a.original, prefix + 'bicuboid-plain-544/')
    extra = read_zip(a.stress, 'bicuboid-stress/')
    large = read_zip(a.enlarged, 'large-replay/')
    src496, src544 = lean(bounded, 'lean/'), lean(plain, 'lean/')
    files = lean(bridge)
    for src in (src496, src544):
        assert all(files[k] == v for k, v in src.items())
    assert set(files) - (set(src496) | set(src544)) == {'Bridge.lean', 'Reading.lean'}
    assert (len(files), len(src496), len(src544)) == (417, 375, 289)
    exclusive = sorted(set(src544) - set(src496))
    assert len(exclusive) == 40
    ext = {name: extra['certificate/' + name] for name in
           ('CornerFloor.lean', 'FiniteOrbit.lean', 'ThinSample.lean')}
    ext.update(lean(large, 'lean/'))
    assert set(ext) == {'CornerFloor.lean', 'FiniteOrbit.lean', 'ThinSample.lean',
                        'LargeRows.lean', 'Relayer.lean'}
    assert not set(ext) & set(files)
    files.update(ext)
    assert len(files) == 422
    for k in ('lake-manifest.json', 'lakefile.toml', 'lean-toolchain'):
        files[k] = bridge[k]
        assert files[k] == bounded['lean/' + k] == plain['lean/' + k]
    assert files['lean-toolchain'].strip() == extra['certificate/lean-toolchain'].strip()
    assert files['lean-toolchain'].strip() == large['lean/lean-toolchain'].strip()
    a.dst.mkdir(parents=True)
    for k, v in files.items():
        q = a.dst / k
        q.parent.mkdir(parents=True, exist_ok=True)
        q.write_bytes(v)
    (a.dst / 'SOURCE_SHA256SUMS').write_text(''.join(
        sha(files[k]) + '  ' + k + '\n' for k in sorted(files)))
    data = dict(archive_sha256={k: sha(v.read_bytes()) for k, v in
        [('companion', a.original), ('stress', a.stress), ('enlarged', a.enlarged)]},
        release496=len(src496), release544=len(src544), common496_544=len(set(src496)&set(src544)),
        added544=exclusive, bridge_modules=417, extensions=sorted(ext), all_modules=422,
        source_manifest_sha256=sha((a.dst/'SOURCE_SHA256SUMS').read_bytes()))
    (a.dst / 'provenance.json').write_text(json.dumps(data, indent=2) + '\n')
    print('Verified 375 modules + 40 plain additions + 2 bridge entries + 5 extensions.')


if __name__ == '__main__':
    main()
