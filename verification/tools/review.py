"""Check the archived paper entry axiom lists. Extracted from the trial28 review tool."""
import re, json, shutil
from check import HOME,FORMAL,ALLOWED,require,digest
from verify_progress import read
EVIDENCE=HOME/'evidence'
COVER=HOME/'coverage'
PRINT=re.compile(r"'(.+?)' depends on axioms: \[([^\]]+)\]")

def put(file,doc,record):
    if record and not file.exists():
        file.parent.mkdir(parents=True,exist_ok=True)
        with file.open('x',encoding='utf8',newline='\n') as f:
            json.dump(doc,f,indent=2,sort_keys=True,ensure_ascii=False)
            f.write('\n')
    require(file.is_file() and read(file)==doc,'evidence mismatch '+str(file))

def checked_entries(version,record):
    out=EVIDENCE/('entries-'+version)
    entries={}
    thms=read(EVIDENCE/version/'theorems.json')
    for i in range(1,7):
        key=f'Paper0{i}'
        f=FORMAL/'Papers'/(key+'.lean')
        names=re.findall(r'^#print axioms (\S+)',f.read_text(encoding='utf8'),re.M)
        require(len(names)==len(set(names)),key+' repeated print')
        log=out/(key+'.log')
        if record and not log.exists():
            out.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(HOME/'tmp'/log.name,log)
        txt=log.read_text(encoding='utf8')
        rows=PRINT.findall(txt)
        require(not PRINT.sub('',txt).strip(),key+' unexpected output')
        require(names==[n for n,_ in rows],key+' incomplete entry')
        data=read(COVER/f'0{i}.json')
        cited={name for row in data for name in row['refs']}
        require(cited<=set(names),key+' missing printed closures')
        for n,text in rows:
            axes={x.strip() for x in text.split(',')}
            require(axes<=ALLOWED and n in thms and axes==set(thms[n]['axioms']),key+' '+n)
        entries[key]=dict(count=len(names),distinct_references=len(cited),source_sha256=digest(f),
                          log_sha256=digest(log))
    put(out/'review.json',entries,record)
    return entries

