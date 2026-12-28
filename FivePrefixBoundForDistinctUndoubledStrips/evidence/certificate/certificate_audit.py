"""Count boxes and check the partition using the actual Lean witness strings.
This script is an independent audit of indices and lengths only. The kernel
checks the cap inequalities as well as the frozen theorem.
Run with a directory containing the CasesNNN.lean files as argument.
"""
import sys,json,re
from pathlib import Path
from collections import Counter
from hashlib import sha256
path=Path(sys.argv[1])
cases=sorted(path.glob('Cases*.lean'))
assert len(cases)==85
stats=Counter()
def final_level(a,count,span):
    x=0
    for _ in range(count):
        width=a&63
        assert 1<=width<=43
        x+=width
        stats['final_boxes']+=1
        stats['triples']+=width*span
        a>>=41
    assert a==0 and x==443
def middle_level(a):
    s=0
    while s<443:
        width=a&63
        assert 1<=width<=43
        if a&64:
            count=(a>>7)&255
            assert count>0
            final_level((a>>15)&((1<<(41*count))-1),count,width)
            stats['middle_split']+=1
            a>>=(15+41*count)
        else:
            stats['middle_boxes']+=1
            stats['triples']+=width*443
            a>>=47
        s+=width
    assert a==0 and s==443
pattern=r'theorem part(\d+)_(\d+) : Ticket (\d+) (\d+) (\d+) :=\s*issue \[(.*?)\] \(by decide \+kernel\)'
j=0
start=0
for f in cases:
    raw=f.read_text()
    items=re.findall(pattern,raw,flags=re.S)
    assert len(items)>0 and len(items)==raw.count('theorem part')
    for first,last,row,lo,hi,block in items:
        assert (int(first),int(last))==(int(row),int(lo))==(j,start)
        stats['tickets']+=1
        for token in block.split(','):
            a=int(token,16)
            w=a&63
            if w in (44,45):
                stats['order_34' if w==44 else 'order_43']+=1
                middle_level(a>>6)
                start+=1
            else:
                assert 1<=w<=43 and (a>>51)==0
                stats['early_boxes']+=1
                stats['triples']+=w*443*443
                start+=w
        assert start==int(hi) and int(lo)<start<=443
        if start==443:
            j+=1
            assert stats['triples']==j*443**3
            start=0
assert (j,start)==(222,0)
stats['rows']=j
stats['boxes']=sum(stats[k] for k in ['early_boxes','middle_boxes','final_boxes'])
stats['third_intervals']=stats['early_boxes']+stats['order_34']+stats['order_43']
print(json.dumps(dict(stats),indent=2))
