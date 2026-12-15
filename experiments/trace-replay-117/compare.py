from pathlib import Path
import sys,subprocess
sys.path.insert(0,str(Path(sys.argv[1]).resolve()/'experiments/global-feedback'))
import frontier
def code(t,env=()):
 if t[0]=='T':return [env.index(t[1])]
 if t[0]=='all':return [-1]+code(t[2],(t[1],)+env)
 return [-2]+code(t[1],env)+code(t[2],env)
def cases():
 for n in range(2,11):
  for t in frontier.small(n):yield t
s=list(cases())
rows=[' '.join(map(str,code(t))) for t in s]
expected=[frontier.profile(t)[1] for t in s]
out=subprocess.run(['lean','-j1','--run','Compare.lean'],input='\n'.join(rows)+'\n',text=True,stdout=subprocess.PIPE,check=True).stdout.splitlines()
assert len(out)==len(expected)
for i,x in enumerate(out):
 actual=tuple(map(int,x.split()))
 if actual!=expected[i]:sys.exit(f'Difference at {s[i]}: {actual}, {expected[i]}')
print('PASS: Lean and Python maximum words agree for',len(out),'closed types of size 2 to 10.')
