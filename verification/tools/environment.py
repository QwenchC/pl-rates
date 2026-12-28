"""Verify the pinned Lean and mathlib source revisions and record local build tools."""
import argparse,json,subprocess
from pathlib import Path
from check import HOME,FORMAL,REV,digest,require

def output(p,*command):
    return subprocess.check_output(command,cwd=p,text=True).strip()
def verify(packages):
    pkgs=packages.resolve()
    dep=pkgs/'mathlib'
    pin=(FORMAL/'lean-toolchain').read_text(encoding='utf8').strip()
    lean=output(FORMAL,'lean','--version')
    lake=output(FORMAL,'lake','--version')
    require(pin.split(':v')[-1] in lean,'wrong Lean version')
    require((dep/'lean-toolchain').read_text().strip()==pin,'mathlib toolchain')
    manifest=json.loads((dep/'lake-manifest.json').read_text(encoding='utf8'))
    modules={'mathlib':REV,**{v['name']:v['rev'] for v in manifest['packages']}}
    require(len(modules)==9,'dependency count')
    table={}
    for name,commit in sorted(modules.items()):
        p=pkgs/name
        git=lambda *a:output(p,'git',*a)
        require(git('rev-parse','HEAD')==commit,name+' mismatched revision')
        require(not git('status','--porcelain','--untracked-files=no'),name+' tracked files modified')
        table[name]=dict(revision=commit,tracked_files_clean=True)
    require((dep/'.lake/build/lib/lean/Mathlib.olean').is_file(),'mathlib build missing')
    return dict(toolchain=pin,lean=lean,lake=lake,packages=table,manifest_sha256=digest(dep/'lake-manifest.json'))

def tools():
    root=Path(output(FORMAL,'lean','--print-prefix'))
    files=['bin/lean','bin/leanchecker','bin/lake','src/lean/LeanChecker.lean','src/lean/Lean/Replay.lean']
    return {name:digest(root/name) for name in files if (root/name).is_file()}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--packages',type=Path,default=FORMAL/'.lake/packages')
    p.add_argument('--record',action='store_true')
    args=p.parse_args()
    target=HOME/'evidence'/'environment.json'
    data=verify(args.packages)
    data['local_sha256']=tools()
    data['prebuilt_paths']=sorted(x.name for x in args.packages.iterdir() if (x/'.lake/build/lib/lean').is_dir())
    if args.record:
        with target.open('x',encoding='utf8',newline='\n') as f:json.dump(data,f,indent=2);f.write('\n')
    ref=json.loads(target.read_text(encoding='utf8'))
    for k in ['toolchain','packages','manifest_sha256']:require(data[k]==ref[k],'mismatch '+k)
    print('PASS',data['toolchain'],len(data['packages']),'clean Git revisions')
    print('Tool hashes agree' if data['local_sha256']==ref['local_sha256'] else 'Note: binary hashes differ from archived host')
