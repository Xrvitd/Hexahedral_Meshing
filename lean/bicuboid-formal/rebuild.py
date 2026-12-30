"""Offline, from-source Lean rebuild. Use a fresh output dir and pinned local mathlib packages."""
import argparse, hashlib, json, os, re, subprocess, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from functools import lru_cache
from pathlib import Path

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--src', type=Path, default=Path('formal'))
    p.add_argument('--build', type=Path, default=Path('build'))
    p.add_argument('--packages', type=Path, required=True)
    p.add_argument('--lean', type=Path, required=True)
    p.add_argument('--jobs', type=int, default=4)
    args = p.parse_args()
    assert __debug__ and 1 <= args.jobs <= 6
    root, dst = args.src.resolve(), args.build.resolve()
    lean = args.lean.resolve()
    if dst.exists():
        raise SystemExit('An empty, new build directory is required.')
    ds = (root / 'SOURCE_SHA256SUMS').read_text().splitlines()
    for rec in ds:
        h, n = rec.split('  ', 1)
        assert hashlib.sha256((root/n).read_bytes()).hexdigest() == h, n
    names = {n for h, n in (rec.split('  ',1)for rec in ds) if n.endswith('.lean')}
    assert names == {str(q.relative_to(root)) for q in root.rglob('*.lean')}
    assert not list(root.rglob('*.olean'))
    version = subprocess.check_output([lean,'--version'],text=True).strip()
    assert 'version 4.24.0,' in version
    print(version,flush=True)
    packages = json.loads((root/'lake-manifest.json').read_text())['packages']
    checked = {}
    paths = []
    for pkg in packages:
        name = pkg['name']
        d = (args.packages/name).resolve()
        rev = subprocess.check_output(['git','-C',d,'rev-parse','HEAD'],text=True).strip()
        assert rev == pkg['rev'], (name, rev, pkg['rev'])
        checked[name] = rev
        folder = d/'.lake/build/lib/lean'
        if folder.exists(): paths.append(folder)
        else: assert name == 'Cli'
    print('Pinned git revisions verified:',len(checked),flush=True)
    assert not any((d/'Cone').exists() or (d/'Bridge.olean').exists() for d in paths)
    mods = {n[:-5].replace('/','.'):n for n in sorted(names)}
    env = os.environ.copy()
    environment_keys = ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_PACKAGE','LEAN_PLUGIN_PATH','LEAN_OPTIONS']
    for key in environment_keys:env.pop(key,None)
    env.update(LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(map(str,[dst/'lib',*paths])))
    parents, direct, children = {}, {}, {k:set()for k in mods}
    for m, n in mods.items():
        lines = (root/n).read_text().splitlines()
        hits = [q for q in lines if re.match(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+',q)]
        assert all(len(q.split())==2 and q.startswith('import ') for q in hits), n
        direct[m] = [q.split()[1] for q in hits]
        dep = {q for q in direct[m] if q in mods}
        extern = sorted(set(direct[m])-dep)
        assert all(q.startswith(('Mathlib.', 'Lean.')) or q=='Std' for q in extern), (m,extern)
        parents[m] = dep
        for x in dep:children[x].add(m)
    @lru_cache(None)
    def importance(m):
        return 1 + max((importance(x) for x in children[m]),default=0)
    ranks={m:importance(m)for m in mods}
    print(len(mods),'modules, longest import chain',max(ranks.values()),flush=True)
    dst.mkdir(parents=True)
    (dst/'lib'/'Cone').mkdir(parents=True)
    (dst/'logs').mkdir()
    (dst/'config.json').write_text(json.dumps(dict(lean=version,packages=checked,
        processes=args.jobs,threads_per_lean=1,clean_objects=True,modules=len(mods),
        imports=direct),indent=2)+'\n')
    def compile_one(m):
        obj = dst/'lib'/(mods[m][:-5]+'.olean')
        obj.parent.mkdir(exist_ok=True,parents=True)
        assert not obj.exists()
        command = [lean,'-j1','-o',obj,mods[m]]
        t=time.monotonic()
        with (dst/'logs'/(m+'.log')).open('wb') as out:
            task = subprocess.run(command,cwd=root,env=env,stdout=out,stderr=subprocess.STDOUT)
        elapsed=time.monotonic()-t
        if task.returncode or not obj.is_file():
            raise RuntimeError(f'Lean exited {task.returncode} on {m}; see {m}.log')
        return elapsed
    pool = ThreadPoolExecutor(max_workers=args.jobs)
    ready = {m for m in mods if not parents[m]}
    running = {}
    complete = set()
    begin=time.monotonic()
    timeline=dst/'times.tsv'
    with timeline.open('x')as data:
        print('module\tseconds\tfinished_after',file=data,flush=True)
        try:
            while ready or running:
                while ready and len(running)<args.jobs:
                    m=min(ready,key=lambda k:(-ranks[k],-len(children[k]),k))
                    ready.remove(m)
                    running[pool.submit(compile_one,m)]=m
                done,_=wait(running,return_when=FIRST_COMPLETED)
                for task in done:
                    m=running.pop(task)
                    sec=task.result()
                    complete.add(m)
                    mark=time.monotonic()-begin
                    print(f'{m}\t{sec:.3f}\t{mark:.3f}',file=data,flush=True)
                    print(f'{len(complete):3}/{len(mods)}  {mark:9.3f} s    {sec:7.3f} s  {m}',flush=True)
                    ready.update(x for x in children[m] if parents[x]<=complete)
        finally:
            pool.shutdown(wait=True)
    assert complete==set(mods)
    assert len(list((dst/'lib').rglob('*.olean')))==len(mods)
    total=time.monotonic()-begin
    print(f'PASS {len(mods)} modules, wall time {total:.3f} s',flush=True)

if __name__ == '__main__':
    main()
