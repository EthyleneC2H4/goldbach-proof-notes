"""Reproduce the locally grouped Main source tree from pinned Git objects.
This does not modify the user's Git checkout. Requires Python 3.10+.
Original packaging assisted by OpenAI GPT-6 and Codex.
"""
from pathlib import Path
from hashlib import sha256
import argparse, json, subprocess as sp, os, time, sys

here=Path(__file__).resolve().parent
def read(filename):return json.loads((here/filename).read_text())
def sh(b):return sha256(b).hexdigest()
def module(m):return Path(*m.split('.')).with_suffix('.lean')
def generate(repo,dest):
    index=read('assembly.json')
    records=read('sources.json')
    replacements=read('names.json')
    rev=index['ref']
    prefix='lean/Migrated/lsernau/grh-lean/grh_show_term/src/'
    assert len(records)==803 and len(replacements)==14
    manifest={v['m']:v for v in records}
    mods=list(manifest)
    names=[str(module(i)) for i in mods]
    assert len(names)==803 and mods[-1]=='Main' and names[-1]=='Main.lean'
    b=sp.run(['git','-C',str(repo),'cat-file','--batch'],check=True,capture_output=True,
             input=b''.join(f'{rev}:{prefix}{fn}\n'.encode() for fn in names)).stdout
    original={}
    pos=0
    for m in mods:
        p=b.index(b'\n',pos)
        h,t,size=b[pos:p].decode().split()
        assert t=='blob'
        pos=p+1
        src=b[pos:pos+int(size)];pos+=int(size)+1
        assert sh(src)==manifest[m]['sha256'],m
        original[m]=src.decode()
    assert pos==len(b)
    print('Verified',len(mods),'original Git files from',rev,flush=True)
    use={}
    def put(m,raw,expected,flags):
        bb=raw.encode()
        if sh(bb)!=expected:raise ValueError(f'group digest mismatch for {m}')
        path=dest/module(m)
        assert path.resolve().is_relative_to(dest.resolve())
        path.parent.mkdir(parents=True,exist_ok=True)
        if path.exists():
            if path.read_bytes()!=bb:raise ValueError(f'output file conflict: {m}')
        else:
            with path.open('xb') as f:f.write(bb)
        return (str(path.relative_to(dest)),flags)
    out=[]
    for j,m in enumerate(index['as_is'],1):
        assert m==mods[j-1]
        use[m]=m
        prefixflags=['-j2','-M4600'] if j!=15 else ['-j1','-M6700','-DElab.async=false']
        out.append(put(m,original[m],manifest[m]['sha256'],prefixflags+
            ['-s400000','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DmaxSynthPendingDepth=3','-Dpp.unicode.fun=true','-DmaxHeartbeats=4000000']))
    for group in index['groups']:
        lo,hi=group['first'],group['last']
        assert lo==len(use)+1
        sub=mods[lo-1:hi]
        deps=[];body=[]
        for i,m in enumerate(sub,lo):
            kept=[]
            for line in original[m].replace('\r\n','\n').replace('\r','\n').splitlines(keepends=True):
                if not line.startswith('import '):
                    kept.append(line)
                    continue
                target=line[7:].split()[0]
                if not target.startswith('Mathlib'):
                    if target in sub:
                        assert sub.index(target)<sub.index(m)
                        continue
                    target=use[target]
                if target not in deps:deps.append(target)
            text=''.join(kept)
            for before,after,k in replacements.get(m,[]):
                assert text.count(before)==k,m
                text=text.replace(before,after)
            if len(sub)>1:
                tag=f'File{i:03}'
                body+=['\n-- '+m+'\nsection '+tag+'\n',text,'\n'+('end\n' if manifest[m]['scope']==1 else '')+'end '+tag+'\n']
            else:body.append(text)
            use[m]=group['name']
        assert deps==group['dependencies']
        raw=''.join('import '+n+'\n' for n in deps)+''.join(body)
        out.append(put(group['name'],raw,group['sha256'],group.get('flags',index['flags'])))
    assert len(out)==175 and len(use)==803
    for fn in ['Entry.lean']:
        o=here/'lean'/fn
        out.append(put(o.stem,o.read_text(),sh(o.read_bytes()),index['flags']))
    print('Reconstructed',len(out)-1,'compilation units and the audit entry',flush=True)
    return out

def compile_all(dest,units):
    if '4.36.0' not in sp.check_output(['lean','--version']).decode():raise RuntimeError('need Lean 4.36.0')
    lp=os.environ['LEAN_PATH']
    env={**os.environ,'LEAN_PATH':str(dest)+os.pathsep+lp}
    prev=sh(json.dumps([read('assembly.json')['ref'],lp,sp.check_output(['lean','--version']).decode()]).encode())
    for i,(name,flags) in enumerate(units,1):
        f=dest/name;o=f.with_suffix('.olean');rec=f.with_suffix('.record');lg=f.with_suffix('.log')
        prev=sh((prev+sh(f.read_bytes())+str(flags)).encode())
        if o.exists() and rec.exists() and rec.read_text()==prev+sh(o.read_bytes()):continue
        print(time.strftime('%F %T'),i,name,flush=True)
        with lg.open('wb') as ff:
            sp.run(['lean',*flags,'-o',str(o.relative_to(dest)),name],cwd=dest,env=env,check=True,stdout=ff,stderr=sp.STDOUT)
        log=lg.read_text()
        assert 'sorryAx' not in log and 'error:' not in log and 'uses \x60sorry\x60' not in log
        if name=='Entry.lean':
            assert ' '.join(log.split()).count('depends on axioms: [propext, Classical.choice, Quot.sound]')==5
            print(log)
        rec.write_text(prev+sh(o.read_bytes()))
    print('PASS',len(units))
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('repo',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--compile',action='store_true')
    args=ap.parse_args()
    out=args.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    result=generate(args.repo.resolve(),out)
    if args.compile:compile_all(out,result)
