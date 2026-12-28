"""Compare a warm and a cold Audit.lean inventory with full record multiplicity."""
import argparse, collections, gzip, json
from check import HOME,require,digest,ALLOWED
from verify_progress import read,check_set

def data(folder):
    with gzip.open(folder/'declarations.jsonl.gz','rt',encoding='utf8') as f:
        return collections.Counter(json.dumps(json.loads(line),sort_keys=True,ensure_ascii=False) for line in f)
def compare(warm,cold,stage=False):
    a=HOME/'evidence'/warm
    b=cold if stage else HOME/'evidence'/cold
    if not stage:
        check_set(a)
        check_set(b)
    require(read(a/'theorems.json')==read(b/'theorems.json'),'named theorem indices differ')
    wa,cb=data(a),data(b)
    extra=[json.loads(s) for s in (cb-wa).elements()]
    require(not (wa-cb),'warm rows not found unchanged in cold audit')
    item=None
    if extra:
        require(len(extra)==1,'review new differences in declaration inventory')
        item=extra[0]
        require(item['name']=='PL01.Family.Interp.Billiard.Dual.shaft.congr_simp' and
                item['module']=='Papers.LedgerRaw' and item['line']==0 and item['type']=='theorem'
                and set(item['axioms'])<=ALLOWED,'unexpected additional declaration')
        require(all(item['name'] not in json.loads(s)['references'] for s in cb),'unexpected reverse dependency')
    print(warm,b.name,len(read(a/'theorems.json')),'identical named theorem records,',
          sum(wa.values()),'common audit rows plus one unreferenced congr_simp theorem' if extra else 'identical audit rows')
    doc={'warm':warm,'cold':b.name,'common_rows':sum(wa.values()),'cold_rows':sum(cb.values()),
        'warm_sha256':digest(a/'declarations.jsonl.gz'),'cold_sha256':digest(b/'declarations.jsonl.gz'),
        'identical_named_theorems':len(read(a/'theorems.json')),'cold_only':item,
        'used_by_local_constants':[]}
    if not stage:
        path=HOME/'evidence'/('audit-diff-'+b.name+'.json')
        if path.exists():require(read(path)==doc,'changed comparison')
        else:
            with path.open('x',encoding='utf8',newline='\n') as f:json.dump(doc,f,ensure_ascii=False,indent=2);f.write('\n')
    return doc
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('warm')
    p.add_argument('cold')
    a=p.parse_args()
    compare(a.warm,a.cold)
