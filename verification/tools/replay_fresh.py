"""Optional second kernel pass on the total environment of the Papers root.
Use the same --out directory produced by check.py, after a successful trial.
"""
import argparse
import datetime as dt
import hashlib
import os
import subprocess
import time
from pathlib import Path
from check import HOME, FORMAL, REV, digest, save, require
from verify_progress import read
from environment import verify as verify_environment

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('trial')
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--packages',type=Path,required=True)
    args=parser.parse_args()
    p=args.out.resolve()
    t=args.trial
    require(t.startswith('trial') and t[5:].isdigit(),'bad trial name')
    packages=args.packages.resolve()
    record=verify_environment(packages)
    cold=HOME/'evidence'/t/'check.json'
    cap=read(cold)
    require(cap['result']=='PASS' and digest(cold)==digest(p/'evidence/check.json'),'need matching replay')
    require(cap['lean']==record['lean'] and cap['mathlib']==REV,'tools mismatch')
    modules={r['module']:r['sha256'] for r in cap['modules']}
    src=p.parent/'source/formal'
    obj=p/'olean'
    require(obj.is_dir() and src.is_dir(),'missing isolated compiled snapshot')
    def check_input():
        files={'.'.join(f.relative_to(obj).with_suffix('').parts):f for f in obj.rglob('*.olean')}
        require(modules.keys()==files.keys(),'different set of object files')
        for m,h in modules.items():
            name=m.replace('.','/')+'.lean'
            require(digest(src/name)==h==digest(FORMAL/name),m)
        hashes={m:digest(q) for m,q in files.items()}
        return hashlib.sha256(''.join(hashes[m]+'  '+m+'\n' for m in sorted(hashes)).encode()).hexdigest()
    env=os.environ.copy()
    env.pop('LEAN_SRC_PATH',None)
    env.update(LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,[obj,*sorted(packages.glob('*/.lake/build/lib/lean'))])))
    dst=HOME/'evidence/fresh'/t
    require(not dst.exists(),'existing additional check')
    before=check_input()
    start=dt.datetime.now(dt.timezone.utc)
    t0=time.monotonic()
    print('Starting second kernel pass on the complete Papers environment',start.isoformat(),flush=True)
    cmd=['leanchecker','--verbose','--fresh','Papers']
    run=subprocess.run(cmd,cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
    elapsed=round(time.monotonic()-t0,3)
    log=run.stdout
    print(log[-1600:],flush=True)
    run.check_returncode()
    require(log.strip()=='replaying Papers with --fresh','unexpected checker output')
    require(check_input()==before,'object file digest changed during replay')
    dst.mkdir(parents=True,exist_ok=False)
    (dst/'kernel.log').write_text(log,encoding='utf8',newline='\n')
    save(dst/'result.json',dict(result='PASS',trial=t,source_check_sha256=digest(cold),
         combined_object_sha256=before,object_count=len(modules),lean=cap['lean'],mathlib=REV,
         command=cmd,exit_code=run.returncode,started=start.isoformat(),seconds=elapsed,
         ended=dt.datetime.now(dt.timezone.utc).isoformat(),log_sha256=digest(dst/'kernel.log')))
    print('PASS full environment',len(modules),'local modules',elapsed,'seconds',flush=True)
if __name__=='__main__':main()
