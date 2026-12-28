"""Compare a new check.py output directory with a pinned development snapshot."""
from pathlib import Path
import argparse, datetime
from check import HOME,REV,ALLOWED,require,digest,graph
from verify_progress import check_set,read
from compare_audits import compare

def evaluate(tag,folder,live=True):
    folder=Path(folder)
    if (folder/'evidence/check.json').exists():folder=folder/'evidence'
    base=HOME/'evidence'/tag
    old=read(base/'status.json')
    rec,named=check_set(folder)
    require(tag=='dev'+str(len(rec['modules'])),f'Wrong snapshot paired with {folder}')
    require(rec['result']=='PASS' and rec['mathlib']==REV,'failed or different mathlib')
    require(rec['lean']==read(HOME/'evidence/environment.json')['lean'],'different Lean build')
    require(rec['audit_program_sha256']==digest(HOME/'tools/Audit.lean'),'different audit')
    require(old['entry_dependencies']==rec['entry_dependencies'],'entry dependencies differ')
    expected={z['module']:(z['sha256'],z['imports']) for z in old['modules']}
    got={z['module']:(z['sha256'],z['imports']) for z in rec['modules']}
    require(expected==got,'source hashes or imports differ')
    if live:
        files,imports,reach=graph()
        require({m:(digest(p),imports[m]) for m,p in files.items()}==got,'live project changed')
        for name,modules in rec['entry_dependencies'].items():
            require(reach(name)==set(modules),name)
    log=(folder/'kernel.log').read_text(encoding='utf8').splitlines()
    require(log==['replaying '+name for name in rec['leanchecker']['modules']],'unexpected kernel output')
    require(len(log)==len(set(log))==len(got),'incomplete kernel coverage')
    require(all(z.get('warnings')==0 for z in rec['modules']),'compiler warnings')
    diff=compare(tag,folder,True)
    inv=rec['inventory']
    require(len(named)==diff['identical_named_theorems'] and inv['rows']==diff['cold_rows'],'audit record count')
    for k in ['named_source_theorems','named_by_library','allowed_axioms','unexpected_axioms']:
        require(old['inventory'][k]==inv[k], k+' changed')
    duration=(datetime.datetime.fromisoformat(rec['ended'])-
              datetime.datetime.fromisoformat(rec['started'])).total_seconds()
    require(duration>0,'timestamps')
    return dict(version=tag,replay=folder.name,lean=rec['lean'],mathlib=rec['mathlib'],
        sources=len(got),replayed=len(log),source_lines=sum(z['lines'] for z in rec['modules']),
        build_seconds=rec['build_seconds'],replay_seconds=rec['leanchecker']['seconds'],
        duration_seconds=round(duration,3),started=rec['started'],ended=rec['ended'],
        named=len(named),rows=inv['rows'],distinct=inv['distinct_names'],
        common_rows=diff['common_rows'],cold_only=diff['cold_only'],
        unexpected_axioms=inv['unexpected_axioms'],axioms=sorted(ALLOWED),
        warnings=0,reachable={n:len(a) for n,a in rec['entry_dependencies'].items()},
        evidence=digest(folder/'check.json'),status='PASS')

if __name__=='__main__':
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('version',help='snapshot, such as dev4210')
    arg.add_argument('output',type=Path,help='check.py --out directory or its evidence subdirectory')
    p=arg.parse_args()
    v=evaluate(p.version,p.output)
    print('PASS',v['sources'],'modules,',v['named'],'named theorem records,',v['common_rows'],'shared audit rows')
