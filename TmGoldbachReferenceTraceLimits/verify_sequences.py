"""Reproduce the witness traces on an unbounded blank tape.
Runs without a SAT solver. All write and direction comparisons are checked
again in the independent Lean development. OpenAI GPT-6 via Codex.
"""
from pathlib import Path as P
from hashlib import sha256
import json,re
here=P(__file__).resolve().parent
tables=json.loads((here/'programs.json').read_text())
def run(name,n):
    rows=tables[name]
    assert all(len(t)==2 for t in rows)
    for t in rows:
        assert all(w=='---' or (w[0] in ['0','1'] and w[1] in ['L','R'] and 0<=w[2]<len(rows)) for w in t)
    state=x=0
    tape=set()
    out=[]
    for i in range(n):
        v=int(x in tape)
        z=rows[state][v]
        if z=='---':return out,i
        w,d,y=z
        out.append([v,int(w),int(d=='R'),state,x])
        if int(w):tape.add(x)
        else:tape.discard(x)
        x+=(1 if d=='R' else -1);state=y
    return out,None
def check():
    ref,stop=run('reference',205)
    assert stop==None and len(ref)==205
    packed=sum((b*4+w*2+d)<<(i*3) for i,(b,w,d,_,_) in enumerate(ref))
    lean=(here/'lean/TraceLaw.lean').read_text()
    assert int(re.search(r'def packed : ℕ :=\s*(\d+)',lean)[1])==packed
    result={}
    for name,limit,halt in [('13',63,63),('14',74,None),('reaches14',73,73),('15',189,255),('16',204,204)]:
        path,when=run(name,500)
        assert any('---' in row for row in tables[name])
        assert path[:limit] and [r[:3]for r in path[:limit]]==[r[:3]for r in ref[:limit]]
        assert when==halt and (len(path)==limit or path[limit][:3]!=ref[limit][:3])
        result[name]={'matched':limit,'observed_stop_within_500':when}
    print(json.dumps(result,indent=2))
if __name__=='__main__':check()
