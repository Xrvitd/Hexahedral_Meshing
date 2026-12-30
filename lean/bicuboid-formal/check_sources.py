"""Validate the source manifest, direct module graph and proof-safety markers."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

FORBIDDEN = re.compile(
    r'\b(?:unsafe|partial|opaque|axiom|axiomsDecl|admit|sorry|sorryAx|native_decide|'
    r'bv_decide|extern|implemented_by|skipKernelTC|trustCompiler|debug|evalExpr|'
    r'addDecl|addDeclCore|run_tac|run_meta|elab|macro|macro_rules|syntax|'
    r'set_option\s+(?!(?:maxHeartbeats|maxRecDepth)\b))\b|#(?:eval|reduce|guard_msgs)\b'
)
COMMENT = re.compile(r'/-(?:[^-]|-(?!/))*-/|--[^\n]*|"(?:[^"\\]|\\.)*"', re.S)


def admitted_files(src):
    m = src / 'SOURCE_SHA256SUMS'
    assert sha256(m.read_bytes()).hexdigest() == json.loads((src / 'provenance.json').read_text())['source_manifest_sha256']
    allowed = {}
    for row in m.read_text().splitlines():
        h, p = row.split('  ', 1)
        assert not Path(p).is_absolute() and '..' not in Path(p).parts and p not in allowed
        assert sha256((src / p).read_bytes()).hexdigest() == h, p
        if p.endswith('.lean'):
            allowed[p[:-5].replace('/', '.')] = src / p
    assert len(allowed) == 422
    return allowed


def check(src):
    allowed = admitted_files(src)
    deps, ext = {}, {'Init'}
    elaborators = []
    kernel = 0
    options = Counter()
    for k, p in sorted(allowed.items()):
        txt = p.read_text()
        s = COMMENT.sub(' ', txt)
        assert not FORBIDDEN.search(s), (k, FORBIDDEN.search(s))
        kernel += len(re.findall(r'\bdecide\s+\+kernel\b', s))
        options.update(re.findall(r'\bset_option\s+([.\w]+)', s))
        elaborators += [k] * len(re.findall(r'\brun_elab\b', s))
        parents = re.findall(r'^import ([.\w]+)\s*$', txt, re.M)
        deps[k] = {n for n in parents if n in allowed}
        ext.update(set(parents) - set(allowed))
    assert elaborators == ['Bridge', 'PlainAudit']
    assert set(options) == {'maxRecDepth','maxHeartbeats'}
    assert all(m == 'Init' or m == 'Std' or m.startswith(('Mathlib.','Lean.')) for m in ext)
    def closure(mod):
        seen, remaining = set(), [mod]
        while remaining:
            x = remaining.pop()
            if x not in seen:
                seen.add(x)
                remaining.extend(deps[x])
        return seen
    assert not any(m.startswith('Cone.Plain') for m in closure('Cone.TriBound'))
    assert {'Cone.PlainBound','Cone.TriBound','Cone.PlainPairs'} <= closure('Bridge')
    assert 'Cone.ShapeWall' in closure('CornerFloor')
    assert 'Cone.MeshChange' in closure('Relayer')
    assert 'Cone.TriBound' in closure('Reading')
    p = json.loads((src/'provenance.json').read_text())
    extensions = [k[:-5] for k in p['extensions']]
    extra = {k[:-5].replace('/','.') for k in p['added544']}
    assert extra - closure('Bridge') == {'PlainAudit'}
    assert closure('Bridge') & set(extensions) == set()
    print('Verified', len(allowed), 'local modules and', len(ext), 'direct external imports')
    print('Source settings', dict(options))
    print('Proof marker scan passed. Explicit decide +kernel sites', kernel)
    print('Only run_elab sites', ', '.join(elaborators))
    print('Additional 544 modules needed by Bridge', len(extra & closure('Bridge')))
    print('Separate dependency audit', sorted(extra - closure('Bridge')))
    for name in ['Cone.TriBound','Cone.PlainBound','Bridge','Reading','Cone','PlainAudit',*extensions]:
        print('Import closure including', name, len(closure(name)))
    return deps, sorted(ext)


def main():
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled.')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--src',type=Path,default=Path('formal'))
    p.add_argument('--packages',type=Path)
    p.add_argument('--external',type=Path,default=Path('external.txt'))
    a=p.parse_args()
    deps, ext = check(a.src)
    assert a.external.read_text().splitlines() == ext
    if a.packages:
        packages = json.loads((a.src / 'lake-manifest.json').read_text())['packages']
        for pkg in packages:
            base = ['git', '--no-optional-locks', '-C', a.packages / pkg['name']]
            h = subprocess.check_output([*base, 'rev-parse','HEAD'], text=True).strip()
            assert h == pkg['rev']
            assert subprocess.check_output([*base,'status','--porcelain','--untracked-files=no']) == b''
            print('Pinned HEAD, clean tracked checkout', pkg['name'], h)
    print('PASS source checks')


if __name__ == '__main__':
    main()
