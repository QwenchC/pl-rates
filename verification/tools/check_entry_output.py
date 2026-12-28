"""Recheck all #print axioms results using only the frozen cold object files."""
from pathlib import Path
import argparse, concurrent.futures, hashlib, os, subprocess
from check import HOME, require, digest
from review import PRINT, put
from verify_progress import read

def run(base,packages,version,trial,jobs):
    base=Path(base).resolve()
    obj=base/'results/olean'
    src=base/'source/formal'
    records=HOME/'evidence'/('entries-'+version)
    expected=read(records/'review.json')
    env=os.environ.copy()
    env.pop('LEAN_SRC_PATH',None)
    env['LEAN_NUM_THREADS']='2'
    env['LEAN_PATH']=os.pathsep.join(map(str,[obj,*sorted(Path(packages).resolve().glob('*/.lake/build/lib/lean'))]))
    def one(i):
        ident=f'Paper0{i}'
        p=src/'Papers'/(ident+'.lean')
        require(digest(p)==expected[ident]['source_sha256'],ident+' source')
        out=subprocess.check_output(['lean','-j2',str(p.relative_to(src))],cwd=src,env=env,stderr=subprocess.STDOUT)
        text=out.decode('utf8')
        reference=(records/(ident+'.log')).read_bytes()
        require(out==reference and not PRINT.sub('',text).strip(),ident+' different output')
        count=len(PRINT.findall(text))
        require(count==expected[ident]['count'],ident)
        return ident,dict(printed=count,log_sha256=hashlib.sha256(out).hexdigest(),exact=True)
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        entries=dict(pool.map(one,range(1,7)))
    put(HOME/'evidence'/('printed-'+trial+'.json'),dict(version=version,trial=trial,entries=entries),True)
    print('PASS',len(entries),'frozen entry files,',sum(e['printed'] for e in entries.values()),'identical print results')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('version')
    p.add_argument('trial')
    p.add_argument('--base',type=Path,required=True)
    p.add_argument('--packages',type=Path,required=True)
    p.add_argument('--jobs',type=int,default=2)
    a=p.parse_args()
    require(a.trial.isalnum() and a.version.isalnum(),'version')
    run(a.base,a.packages,a.version,a.trial,a.jobs)
