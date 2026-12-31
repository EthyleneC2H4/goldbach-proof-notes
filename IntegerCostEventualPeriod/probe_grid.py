"""Numerical cross-checks of the three-denomination sharpness family.
The Lean proof does not rely on any of these finite tests.
OpenAI GPT-6 and Codex assisted.
"""
from pathlib import Path
import json
out=[]
for h in range(2,121):
    f=[0]
    boundary=(h-1)*h
    top=boundary+6*h
    for x in range(1,top+1):
        f.append(min([1+f[x-1]]+[f[x-j]for j in (h,h+1) if x>=j]))
    failure=[x for x in range(top-h+1)if f[x+h]!=f[x]]
    assert failure[-1]==boundary-1
    assert f[boundary-1]==1 and f[boundary-1+h]==0
    assert f.index(0,1)==h
    # Use the exact nonnegative representation at each sample as a separate check.
    for n in (h-1,h,h+1,boundary-1,boundary,boundary+h-1,top):
        slack=min((n-z*(h+1))%h for z in range(n//(h+1)+1))
        assert slack==f[n]
    out.append(dict(h=h,H=h+1,onset=boundary,last_failure=boundary-1,checked_through=top))
Path('examples.json').write_text(json.dumps(out,indent=2)+'\n')
print(len(out),out[-1])
