"""Follow local constants in types and proof bodies recorded by Audit.lean.
This provides supporting dependency evidence. It makes no semantic claims
about the equivalence of the paper and a theorem statement.
"""
import argparse, gzip, json, collections
from check import HOME,require
from verify_progress import check_set,read

root='PL01.Family.'
iv='PG.Transfer.'
bank=iv+'Seed.Bank.'
ii='RealSigns.Rates.'
iii='TwoQuery.Dual.'
vi='Coin.Noise.'
signs=[bank+'Cert.Calc.ok'+k+t for k in 'SABCDGH' for t in 'LH']
def cells(code,groups):
    return [vi+f'Curve.Stage{word}{code}.clear{i}' for word,n in groups for i in range(n)]
witnesses={
    iv+'Domain.sharp_all':signs+[bank+'line_budget',bank+'round_budget',bank+'integrate',
        iv+'Seed.Mirror.Weave.radial_weight',iv+'Seed.Mirror.Weave.straight_weight',
        iv+'Frame.Join.sharp_except_high'],
    ii+'flat_only':[ii+'angle_obstruction',ii+'HermiteLindemann'],
    ii+'mixed_only':[ii+'angle_obstruction',ii+'GelfondSchneider'],
    ii+'angle_obstruction':[ii+'angular_reduction'],
    iii+'Coin.from_geometry':[iii+'Coin.probe',iii+'Certificate.master',iii+'Certificate.corrected'],
    iii+'Certificate.unique_repair':[iii+'flat_travel',iii+'Certificate.signed_iff',iii+'Certificate.master'],
    'TwoQuery.Profile.leading_gain':['TwoQuery.Profile.EndSeries','TwoQuery.Profile.power_series'],
    'TwoQuery.Profile.gain_limit':['Coin.Fixed.Core.Steps.deterministic'],
    vi+'threshold_improved':cells('I',[('Obs',7),('Wall',7),('Pre',1),('Post',7)])+
         [vi+'Best.forced_radius',vi+'Best.one_price',vi+'attained',vi+'Curve.initial_of_curve'],
    vi+'slope_improved':cells('R',[('Obs',8),('Wall',7)]),
    vi+'compare':[vi+'JointAlong',vi+'asymptotic_slope','Coin.Fixed.Core.Steps.deterministic'],
    vi+'model':[vi+'conic',vi+'extend_long',vi+'asymptotic_slope'],
    vi+'finite_limit':[vi+'simultaneous',vi+'extract'],
    vi+'original_max':[vi+'attained',vi+'decode']}
exclude={ii+'flat_only':[ii+'GelfondSchneider'],ii+'mixed_only':[ii+'HermiteLindemann'],
         ii+'angle_obstruction':[ii+'GelfondSchneider',ii+'HermiteLindemann'],
         'TwoQuery.Profile.gain_limit':['TwoQuery.Profile.EndSeries'],vi+'model':[vi+'JointAlong'],
         vi+'threshold_improved':[vi+'JointAlong'],vi+'slope_improved':[vi+'JointAlong']}

def inspect(tag):
    path=HOME/'evidence'/tag
    _,thms=check_set(path)
    refs=collections.defaultdict(set)
    with gzip.open(path/'declarations.jsonl.gz','rt',encoding='utf8') as fh:
        for line in fh:
            a=json.loads(line)
            refs[a['name']].update(a['references'])
    results={}
    for k,targets in witnesses.items():
        start=root+k
        require(start in thms,start)
        prev={start:None}
        queue=collections.deque([start])
        while queue:
            item=queue.popleft()
            for j in sorted(refs.get(item,())):
                if j not in prev:
                    prev[j]=item
                    queue.append(j)
        chains={}
        for n in targets:
            x=root+n
            require(x in prev,k+' missing '+n)
            chain=[]
            while x:
                chain.append(x)
                x=prev[x]
            chains[n]=chain[::-1]
        for n in exclude.get(k,[]):
            require(root+n not in prev,k+' unexpected '+n)
        results[k]={'local_names_reached':len(prev),'statement':thms[start]['statement'],
                    'paths':chains,'excluded':exclude.get(k,[])}
        print(k,len(chains),'dependency paths',len(exclude.get(k,[])),'exclusions')
    return results

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('tag')
    p.add_argument('--compare')
    a=p.parse_args()
    record=inspect(a.tag)
    out=HOME/'coverage'/('paths-'+a.tag+'.json')
    if out.exists():require(record==read(out),'changed audit graph')
    else:
        with out.open('x',encoding='utf8',newline='\n') as f:json.dump(record,f,ensure_ascii=False,indent=2);f.write('\n')
    if a.compare:
        require(record==inspect(a.compare),'different dependency paths')
        print('All selected dependency paths and paired theorem types match.')
