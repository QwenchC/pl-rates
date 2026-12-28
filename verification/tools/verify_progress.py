"""Validate archived source hashes, theorem inventories, replay logs and paper mappings.
No Lean invocation here. To replay the proofs themselves use tools/check.py.
"""
from pathlib import Path
from collections import Counter
import argparse, gzip, json, re
from check import HOME, FORMAL, ALLOWED, digest, graph, require

evidence=HOME/'evidence'
def read(p):
    return json.loads(p.read_text(encoding='utf8'))

def check_set(path):
    replay=(path/'check.json').is_file()
    record=read(path/('check.json' if replay else 'status.json'))
    names={v['module']:v for v in record['modules']}
    require(len(names)==len(record['modules']), 'duplicate module')
    for m,r in names.items():
        file=FORMAL/(m.replace('.','/')+'.lean')
        if m.startswith('Papers.Paper0'):
            alt=path/(m.split('.')[-1]+'.lean.txt')
            if alt.is_file():file=alt
            elif digest(file)!=r['sha256']:
                file=evidence/'dev1544'/(m.split('.')[-1]+'.lean.txt')
        require(digest(file)==r['sha256'],path.name+' source '+m)
        require(not r.get('warnings',0),path.name+' warnings '+m)
    for f,h in record.get('evidence_sha256',{}).items():
        require(digest(path/f)==h,path.name+' '+f)
    if 'theorems_sha256' in record:
        require(digest(path/'theorems.json')==record['theorems_sha256'],'theorem inventory hash')
    if 'audit_program_sha256' in record:
        require(digest(HOME/'tools/Audit.lean')==record['audit_program_sha256'],'audit tool')
    inv=record['inventory']
    require(not inv['unexpected_axioms'] and set(inv['allowed_axioms'])==ALLOWED, 'axiom list')
    thms=read(path/'theorems.json')
    require(len(thms)==inv['named_source_theorems'], 'named theorem count')
    require(all(set(a['axioms'])<=ALLOWED and a['module'] in names for a in thms.values()),'theorem metadata')
    if (path/'declarations.jsonl.gz').exists():
        counts=Counter()
        with gzip.open(path/'declarations.jsonl.gz','rt',encoding='utf8') as f:
            for line in f:
                a=json.loads(line)
                counts[a['module']]+=1
                require(set(a['axioms'])<=ALLOWED and a['type'] not in ('postulate','quotient'),a['name'])
        require(sum(counts.values())==inv['rows'] and counts==Counter(inv['counts_by_module']), 'declaration counts')
    if replay:
        require(record['result']=='PASS',path.name+' did not pass')
        log=(path/'kernel.log').read_text(encoding='utf8')
        modules=re.findall(r'^replaying (\S+)',log,re.M)
        require(len(modules)==len(names) and set(modules)==set(names),path.name+' incomplete kernel replay')
        require(modules==record['leanchecker']['modules'],path.name+' replay order')
        dev=evidence/('dev'+str(len(names)))
        if dev.exists():
            sd=read(dev/'status.json')
            require({n:v['sha256'] for n,v in names.items()}==
                    {v['module']:v['sha256'] for v in sd['modules']},'dev sources differ')
            require(read(dev/'theorems.json')==thms,'dev theorem index differs')
    print(path.name,'replay record' if replay else 'development audit',len(names),len(thms),'OK')
    return record,thms

def extract(source,i):
    directory=next(source.glob(f'{i:02d}-*'))/'sections'
    out={}
    for f in sorted(directory.glob('*.tex')):
        counts=Counter()
        s=f.read_text(encoding='utf8')
        for m in re.finditer(r'\\begin\{(thm|prop|lem|cor)\}(?:\[[^\]]*\])?\s*(?:\\label\{([^}]+)\})?',s):
            counts[m[1]]+=1
            name=m[2] or f'{f.name[:2]}:{m[1]}:{counts[m[1]]}'
            require(name not in out,'duplicate manuscript label '+name)
            out[name]={'file':f.relative_to(source).as_posix(),'line':s.count('\n',0,m.start())+1,
                       'kind':m[1],'sha256':digest(f)}
    return out

def correspondence(tag,source,output=None):
    path=evidence/tag
    rec,thms=check_set(path)
    live,imps,reach=graph()
    require({n:digest(f) for n,f in live.items()}=={f['module']:f['sha256'] for f in rec['modules']},
            'live sources differ from selected mapping snapshot')
    all_rows=[]
    valid={'proved','conditional','corrected','partial','alternative','open'}
    for i in range(1,7):
        e=f'Papers.Paper0{i}'
        deps=reach(e)
        require(deps==set(rec['entry_dependencies'][e]),e+' dependency list')
        rows=read(HOME/f'coverage/0{i}.json')
        labels=[r['label'] for r in rows]
        require(len(labels)==len(set(labels)),e+' duplicated label')
        ms=extract(source,i) if source else None
        if ms is not None:require(set(labels)==set(ms),e+' manuscript labels '+str(set(labels)^set(ms)))
        for r in rows:
            require(r['status'] in valid and (r['refs'] or r['status']=='open'),str(r))
            require((r['status']=='proved')== (not r['missing']),r['label']+' qualification')
            links=[]
            for n in r['refs']:
                require(n in thms and thms[n]['module'] in deps,e+' theorem '+n)
                a=thms[n]
                links.append({'name':n,'module':a['module'],'line':a['line']})
            all_rows.append(dict(r,paper=i,source=ms[r['label']] if ms else None,declarations=links))
        print(e,len(labels),sum(len(r['refs']) for r in rows),'references',dict(Counter(r['status'] for r in rows)))
    print(len(all_rows),'claims',dict(Counter(r['status'] for r in all_rows)))
    if output:
        require(source is not None,'manuscript source required to generate index')
        content=json.dumps({'snapshot':tag,'items':all_rows},ensure_ascii=False,indent=2)+'\n'
        if output.exists(): require(output.read_text(encoding='utf8')==content,'index changed')
        else:
            with output.open('x',encoding='utf8',newline='\n') as f:f.write(content)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--current',default='dev4210')
    parser.add_argument('--source',type=Path,default=HOME/'original-sections')
    parser.add_argument('--index',type=Path)
    a=parser.parse_args()
    for p in sorted(evidence.iterdir()):
        if p.name!=a.current and any((p/f).is_file() for f in ('check.json','status.json')):check_set(p)
    source=a.source if a.source.is_dir() else None
    if not source:print('Manuscript tree unavailable. Checking Lean references only.')
    correspondence(a.current,source,a.index)

if __name__=='__main__':main()
