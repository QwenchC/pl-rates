"""Check how the installed kernel replayer's safety filter affects this project."""
import json,gzip,argparse
from pathlib import Path
from check import HOME,require,digest
from verify_progress import read
from review import put

def parse(log):
    skip=[]
    total=None
    for line in log.splitlines():
        kind,data=line.split('\t',1)
        row=json.loads(data)
        if kind=='SKIP':skip.append(row)
        else:
            require(kind=='TOTAL' and total is None,kind)
            total=row
    return {'probe':digest(HOME/'tools/KernelScope.lean'),'counts':total,'skipped':sorted(skip,key=lambda a:(a['module'],a['name']))}

def verify(tag,log=None):
    target=HOME/'evidence'/('scope-'+tag+'.json')
    if log is not None:
        put(target,parse(log.read_text(encoding='utf8')),True)
    meta=read(target)
    require(meta['probe']==digest(HOME/'tools/KernelScope.lean'),'scope query changed')
    total=meta['counts']
    aux={a['name']:a for a in meta['skipped']}
    require(total['filteredProofs']==0 and not any(a['theorem'] for a in aux.values()),'skipped theorem')
    require(total['filtered']==len(aux)==len(meta['skipped']),'skipped set size')
    require(all(n.endswith('._unsafe_rec') and a['isPartial'] and not a['isUnsafe'] for n,a in aux.items()),
            'non-wrapper declaration excluded')
    folder=HOME/'evidence'/tag
    rec=read(folder/('status.json' if tag.startswith('dev') else 'check.json'))
    require(len(rec['modules'])==total['projectModules'] and total['localRows']==rec['inventory']['rows'],'version')
    proofs,rows,found=0,0,set()
    with gzip.open(folder/'declarations.jsonl.gz','rt',encoding='utf8') as f:
        for raw in f:
            a=json.loads(raw);rows+=1
            name=a['name']
            if a['type']=='theorem':proofs+=1
            if name in aux:
                require(a['module']==aux[name]['module'] and a['type']!='theorem',name)
                found.add(name)
            else:
                require(not (set(a['references'])&aux.keys()),name+' uses an execution wrapper')
    require(proofs==total['proofRows'] and rows==total['localRows'] and found==aux.keys(),'incomplete audit')
    require(not set(read(folder/'theorems.json'))&aux.keys(),'excluded public theorem')
    print('PASS',tag,proofs,'theorem records,',len(aux),'isolated compiler wrappers, no skipped theorem')
    return total

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('tag')
    p.add_argument('--log',type=Path)
    a=p.parse_args()
    verify(a.tag,a.log)
