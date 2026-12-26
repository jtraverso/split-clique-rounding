"""Rebuild in a fresh directory using an existing checkout of the pinned Mathlib."""
from pathlib import Path
import sys,hashlib,os,tempfile,shutil,subprocess,json,re,concurrent.futures
sys.stdout.reconfigure(encoding="utf-8")
root=Path(__file__).resolve().parent
deps=Path(sys.argv[1]).resolve()
if (deps/'mathlib/.git/HEAD').read_text().strip()!='56a005855ea17e0b0958f73ec801ae140b0a1679':
    raise ValueError('Expected the pinned detached checkout')
layers=[["GraphBase/Clique/Partition","PrimeNumberTheoremAnd/Sobolev","PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support","PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics"],["PrimeNumberTheoremAnd/Fourier","GraphBase/Clique/CliqueSets","Support/Base","PrimeNumberTheoremAnd/SmoothExistence"],["PrimeNumberTheoremAnd/Wiener","GapExtremal/Defs","Support/Dual","Support/Primal","Support/Rank","Support/Fill","Transition/Mixed","Transition/Words"],["GapExtremal/Count","Support/Face","Transition/Orders"],["Support/Cost","Support/Pad"],["Support"],["Transition/Blocks"],["Transition/Design","Transition/Net","Transition/Lower"],["Transition/Bounds","Transition/Limits","Transition/Rigidity"],["Transition/Physical","Transition/Profile"],["Transition/Identity"],["Transition"],["Audit"],["Consequences"]]
mods=sum(layers,[])
with tempfile.TemporaryDirectory(dir=root.parent,prefix='build-') as tmp:
    work=Path(tmp)
    for m in mods+['lean-toolchain']:
        f=m+'.lean' if m!='lean-toolchain' else m
        (work/f).parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(root/f,work/f)
        print(hashlib.sha256((root/f).read_bytes()).hexdigest(),f,flush=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(work)]+[str(d/'.lake/build/lib/lean') for d in deps.iterdir() if d.is_dir()]),LEAN_NUM_THREADS='3')
    def run(m):
        p=subprocess.run(['lean','-o',m+'.olean',m+'.lean'],cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
        print(m,p.returncode,p.stdout,flush=True)
        p.check_returncode()
        if m in ('Audit','Consequences'):
            checks=(work/(m+'.lean')).read_text().count('#print axioms')
            cases=re.findall(r"depends on axioms:\s*\[(.*?)\]",p.stdout,re.S)
            assert len(cases)+p.stdout.count('does not depend on any axioms')==checks
            for a in cases: assert set(re.split(r',\s*',a))<={'propext','Classical.choice','Quot.sound'}
            print('PASS',checks,'axiom queries, only foundational axioms',flush=True)
    subprocess.run(['lean','--version'],cwd=work,check=True)
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        for layer in layers: list(pool.map(run,layer))


