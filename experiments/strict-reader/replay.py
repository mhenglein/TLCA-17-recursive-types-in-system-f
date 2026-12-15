"""Run the two independent Lean slices serially, keeping all outputs private."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
root = here.parents[1]
os.environ['LEAN_NUM_THREADS'] = '1'
for task in sys.argv[1:] or ['Barrier', 'ShadowStep']:
    tree = root / {'Barrier':'proof', 'ShadowStep':'formal'}[task]
    lean = Path(subprocess.check_output(['lean','--print-prefix'],cwd=tree,text=True).strip())/'bin'/'lean'
    print(subprocess.check_output([lean,'--version'],text=True).strip(), task, flush=True)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        os.environ['LEAN_PATH'] = str(work)
        visited = set()
        def build(name):
            if name in visited:
                return
            visited.add(name)
            filename = name.replace('.','/')+'.lean'
            src = ((here if name==task else tree)/filename).read_text()
            for line in src.splitlines():
                if line.startswith('import '):
                    build(line.split()[1])
            target = work/filename
            target.parent.mkdir(exist_ok=True,parents=True)
            target.write_text(src)
            p = subprocess.run([lean,'-j1','-M','1600','-o',str(target.with_suffix('.olean')),filename],
                               cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if name == task and ('sorryAx' in p.stdout or 'warning:' in p.stdout):
                raise ValueError(p.stdout)
            if p.returncode or name==task:
                print(p.stdout,flush=True)
            p.check_returncode()
        build(task)
        print(len(visited),'modules checked',flush=True)
        result = subprocess.run([lean.with_name('leanchecker'),'--fresh','-v',task],cwd=work,
                                text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if result.returncode or f'replaying {task} with --fresh' not in result.stdout.splitlines():
            raise ValueError(result.stdout[-2000:])
        print('PASS fresh kernel replay',task,flush=True)
