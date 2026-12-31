"""Rebuild the exact trusted dependencies from the designated checkout."""
import json,sys,subprocess,hashlib
from pathlib import Path as P
repo,out=P(sys.argv[1]).resolve(),P(sys.argv[2]).resolve()
info=json.loads(P(__file__).with_name('gt-plan.json').read_text())
previous=set()
for item in info['rows']:
    k=item['module']
    assert set(item['deps'])<=previous
    previous.add(k)
    f=P(item['file']).relative_to('lean')
    assert f==P(*k.split('.')).with_suffix('.lean')
    file=out/f
    assert file.resolve().is_relative_to(out)
    bb=subprocess.check_output(['git','-C',str(repo),'show',info['rev']+':'+item['file']])
    if hashlib.sha256(bb).hexdigest()!=item['sha256']:raise ValueError(k)
    file.parent.mkdir(exist_ok=True,parents=True)
    with file.open('xb')as g:g.write(bb)
    print(f.with_suffix(''))
