"""Check coverage and correspondence of a new build, or inspect archived logs without compiling."""
from pathlib import Path
from hashlib import sha256
import argparse, csv, json, re
from generate_audit import ROOTS, RULES, render
from check_sources import admitted_files

def verify(recorded):
    if not __debug__: raise SystemExit('Use Python with assertions enabled.')
    root = Path('evidence' if recorded else 'build')
    if recorded:
        for row in Path('SHA256SUMS').read_text().splitlines():
            h, name = row.split('  ', 1)
            assert not Path(name).is_absolute() and '..' not in Path(name).parts
            assert sha256(Path(name).read_bytes()).hexdigest() == h, name
    config = json.loads((root/'config.json').read_text())
    files = admitted_files(Path('formal'))
    mods = set(files)
    order = Path('order.txt').read_text().splitlines()
    rows = list(csv.DictReader((root/'times.tsv').open(),delimiter='\t'))
    output_order = [r['module'] for r in rows]
    assert len(rows)==len(order)==len(files)==config['modules']==422
    assert config['threads_per_lean']==1 and 1 <= config['processes'] <= 6
    assert 'version 4.24.0,' in config['lean'] and config['clean_objects']
    assert config['packages']=={p['name']:p['rev']for p in json.loads(Path('formal/lake-manifest.json').read_text())['packages']}
    imports = {m: re.findall(r'^import ([.\w]+)\s*$',q.read_text(),re.M) for m,q in files.items()}
    assert imports == config['imports']
    ext = {'Init'} | (set(a for li in imports.values() for a in li)-mods)
    assert sorted(ext) == Path('external.txt').read_text().splitlines()
    for seq in (order,output_order):
        done = set()
        for m in seq:
            assert m not in done and (set(imports[m]) & mods) <= done, m
            done.add(m)
        assert done == mods
    assert all(0<=float(r['seconds']) <= float(r['finished_after'])+.0011 for r in rows)
    if not recorded:
        assert {str(p.relative_to(root/'lib').with_suffix('')).replace('/','.')for p in (root/'lib').rglob('*.olean')}==mods
        assert {q.stem for q in (root/'logs').glob('*.log')} == mods
    assert (root/'sources.log').read_text().strip().endswith('PASS source checks')
    build = (root/'rebuild.log').read_text().strip()
    assert re.match(r'^PASS 422 modules, wall time [0-9.]+ s$',build.splitlines()[-1])
    assert [s.split()[-1]for s in build.splitlines()if '/422' in s] == output_order
    logs = '\n'.join(p.read_text() for p in sorted((root/'logs').glob('*.log')))
    audit = (root/'audit.log').read_text()
    replay = (root/'kernel.log').read_text()
    statements = (root/'statements.log').read_text()
    for name in ['trident_intact','common_bounds','linkedTwo_intact','bound_at_face','s08_corner',
                 'wall_limit','forced_bad_corner','Relayer.relayer','LargeRows.nested']:
        assert name in statements
    for text in [build, logs, audit, replay, statements]:
        assert not re.search(r'\b(?:sorryAx|sorry|admit|native_decide|trustCompiler)\b|error:|warning:|uncaught exception:',text)
    ax = re.findall(r'depends on axioms:\s*\[([^\]]*)\]',logs)
    allowed = {'propext','Classical.choice','Quot.sound'}
    assert all({s.strip() for s in li.split(',')} <= allowed for li in ax)
    assert len(ax)==logs.count('depends on axioms:')==423
    assert logs.count('does not depend on any axioms') == 18
    assert len(re.findall(r'^PASS HexMesh.Cone.Shell.Original.plain',logs,re.M))==2
    assert len(re.findall(r'^CHECKED HexMesh\.',logs,re.M))==6
    assert Path('Audit.lean').read_text()==render(sorted(files),ROOTS,RULES)
    assert re.findall(r'^ROOT (\S+)',audit,re.M)==ROOTS
    reported = set()
    for entry in audit.splitlines():
        if entry.startswith('ROOT '): owner = entry.split()[1]
        if entry.startswith('  '): reported.add((owner,*entry.split()))
    expected = {(owner,test,n)for owner,must,avoid in RULES for test,ns in [('REQUIRED',must),('ABSENT',avoid)]for n in ns}
    assert reported == expected
    n, decl, th = map(int,re.search(r'^ALL modules (\d+), local constants (\d+), theorem declarations (\d+)$',audit,re.M).groups())
    helpers = len(re.findall(r'^COMPILER helper \S+\._unsafe_rec$',audit,re.M))
    assert f'ALL generated recursion helpers {helpers}, dependencies on these helpers 0' in audit
    dep = int(re.search(r'^ALL dependency graph (\d+), unsafe or partial dependencies 0$',audit,re.M).group(1))
    assert 'ALL transitive axioms [propext, Classical.choice, Quot.sound]' in audit
    assert re.match(rf'^EXTERNAL {len(ext)} imports, trust level 0$',replay,re.M)
    checked = re.findall(r'^CHECKED (\S+) (\d+) declarations (\d+) ms$',replay,re.M)
    assert [x[0] for x in checked] == order
    same = re.findall(r'^IDENTICAL (\S+) (\S+)$',replay,re.M)
    assert all(m in mods and name.endswith('.eq_1') for m,name in same)
    vals = re.fullmatch(r'TOTAL (\d+) modules, (\d+) local declarations, (\d+) theorem declarations, (\d+) identical theorem copies, (\d+) omitted compiler helpers, (\d+) ms',replay.strip().splitlines()[-1])
    assert vals
    count,unique,proofs,copies,omitted,ms = map(int,vals.groups())
    assert count == n == len(order) and copies == len(same) and helpers == omitted
    assert decl == unique + helpers + copies and th == proofs + copies
    assert sum(int(x[1])for x in checked)==unique
    print('PASS', 'archived evidence (no compilation)' if recorded else 'fresh verification')
    print(build.splitlines()[-1])
    print(f'{unique} distinct local declarations, including {proofs} theorems, replayed in {ms/1000:.3f} s')
    print(f'{copies} identical theorem copies, {helpers} unreachable compiler recursion helpers')
    print(f'{dep} transitively reachable names, standard axioms only, no unsafe or partial dependencies')
    print(f'{len(ROOTS)} audited roots, {len(reported)} dependency assertions, {len(ax)+18} original axiom reports')

if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--recorded',action='store_true',help='Verify the archived evidence without invoking Lean.')
    verify(p.parse_args().recorded)
