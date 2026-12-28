from pathlib import Path
import os,subprocess,sys
root=Path(__file__).resolve().parent
os.chdir(root)
out=root/'replay'
out.mkdir(exist_ok=True)
env=dict(os.environ)
env['LEAN_PATH']=str(out)+os.pathsep+env.get('LEAN_PATH','')
lean=os.environ.get('LEAN','lean')
def run(*cmd):
    z=subprocess.run(cmd,env=env,capture_output=True,encoding='utf8')
    t=z.stdout+z.stderr
    print(t,flush=True)
    if z.returncode or 'sorryAx' in t or 'ofReduceBool' in t:
        raise SystemExit(1)
    return t
with open(out/'build.log','w',encoding='utf8') as f:
    version=run(lean,'--version')
    if '4.19.0' not in version: raise SystemExit('Need Lean 4.19.0')
    f.write(version)
    for name in Path('modules.txt').read_text().splitlines():
        path=out/(name+'.olean')
        path.parent.mkdir(exist_ok=True)
        print(name,flush=True)
        f.write(name+'\n'+run(lean,'-DwarningAsError=true','-o',str(path),name+'.lean'))
        f.flush()
for script in ('bounds.py','gain.py','density.py'):
    (out/(script+'.log')).write_text(run(sys.executable,'-B',script),encoding='utf8')
