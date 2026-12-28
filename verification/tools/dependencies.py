"""Trace each mapped theorem's project-local dependencies through types and proof terms.
Generated auxiliary copies are counted once by Lean name. They must agree on
the sets of transitive axioms and project-local references.
"""
import argparse
import gzip
import json
import collections
from check import require,ALLOWED,HOME
from verify_progress import read
from review import put

def analyze(tag,dev):
    folder=HOME/'evidence'/tag
    named=read(folder/'theorems.json')
    uses,axes,origins={},{},collections.defaultdict(set)
    rows=0
    with gzip.open(folder/'declarations.jsonl.gz','rt',encoding='utf8') as fh:
        for raw in fh:
            t=json.loads(raw)
            name=t['name']
            rows+=1
            if name in uses:
                require(name not in named and t['type']=='theorem' and t['line']==0,('duplicated declaration',name))
                require(uses[name]==set(t['references']) and axes[name]==set(t['axioms']),
                        ('different auxiliary dependencies',name))
            origins[name].add(t['module'])
            uses[name]=set(t['references'])
            axes[name]=set(t['axioms'])
    unseen=set().union(*uses.values())-uses.keys()
    require(not unseen,('unresolved local references',sorted(unseen)[:4]))
    record=read(folder/('check.json' if (folder/'check.json').is_file() else 'status.json'))
    inv=record['inventory']
    require(rows==inv['rows'] and len(uses)==inv['distinct_names'],'declaration counts')
    out={}
    claims=read(HOME/'coverage'/f'review-{dev}.json')['items']
    for item in claims:
        num=item['paper']
        mods=set(record['entry_dependencies'][f'Papers.Paper0{num}'])
        seeds=set(item['refs'])
        queue=list(seeds)
        seen=set(seeds)
        while queue:
            n=queue.pop()
            for m in uses[n]:
                if m not in seen:
                    queue.append(m)
                    seen.add(m)
        require(all(origins[v] & mods for v in seen),('entry dependency not imported',item['id']))
        keep=sorted(seen & named.keys())
        direct=set().union(*(axes[t] for t in seeds))
        inherited=set().union(*(axes[t] for t in seen))
        require(inherited<=direct<=ALLOWED,('axioms',item['id'],inherited,direct))
        hit=sorted({named[t]['module'] for t in keep})
        out[item['id']]=dict(label=item['source']['label'],roots=item['refs'],
               local_declarations=len(seen),named_theorems=len(keep),
               theorem_modules=hit,dependency_names=keep,axioms=sorted(inherited))
    audit=dict(rows=rows,distinct=len(uses),extra_occurrences=rows-len(uses),
               repeated_auxiliaries={k:sorted(v) for k,v in origins.items() if len(v)>1})
    return out,audit

def check(dev,cold=None,record=False):
    a,sa=analyze(dev,dev)
    put(HOME/'coverage'/f'chains-{dev}.json',a,record)
    put(HOME/'evidence'/f'entries-{dev}'/'auxiliary.json',sa,record)
    print('PASS',len(a),'claim closures',sa['rows'],'rows',sa['distinct'],'names',
          len(sa['repeated_auxiliaries']),'auxiliary names in multiple modules')
    if cold is not None:
        b,sb=analyze(cold,dev)
        require(a==b,'cold theorem closures differ')
        put(HOME/'evidence'/('auxiliary-'+cold+'.json'),sb,record)
        print('PASS',cold,'matches all linked theorem closures')
    return a

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('dev')
    p.add_argument('--trial')
    p.add_argument('--record',action='store_true')
    args=p.parse_args()
    check(args.dev,args.trial,args.record)
