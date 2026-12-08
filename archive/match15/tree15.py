"""Synthetic match experiment on UpperPad7's physical frame definitions."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent;ROOT=HERE.parent
sys.path.insert(0,str(ROOT/"upperpad"))
from tree import Meter,Key,leaf,merge,physical,node,pad_frame,climb,path,carry370
LABELS=160;LCAP=1024;RCAP=32768;MASK=32767<<16
def label(x):return (x>>16)&32767
def trial(H,seed,raw,side,j):
    h0=6 if side else 5;i=7;a=H(pad_frame(seed,side,j));raw[h0,i]=a
    for h in range(h0,8):
        b=raw[h,i^1];a=merge(H,132,h,i//2,b,a) if i&1 else merge(H,132,h,i//2,a,b)
        i//=2;raw[h+1,i]=a
    return label(node(a,120,132))
def keygen15(H,seed,lc=LCAP,rc=RCAP):
    if len(seed)!=16:raise ValueError("seed length")
    raw={(0,physical(i)):leaf(H,seed,i) for i in range(416)}
    for h in range(8):
        for i in range(1<<(8-h)):
            if (h,2*i) in raw and (h,2*i+1) in raw:
                raw[h+1,i]=merge(H,132,h,i,raw[h,2*i],raw[h,2*i+1])
    pre=H.blocks;seen={}
    for j in range(lc):
        y=trial(H,seed,raw,0,j);seen.setdefault(y,j)
        if len(seen)==LABELS:break
    else:return None
    l=j+1
    for j in range(rc):
        y=trial(H,seed,raw,1,j)
        if y in seen:break
    else:return None
    r=j+1;win=seen[y];assert trial(H,seed,raw,0,win)==y
    a,b=raw[8,0],raw[8,1];ch=(node(a,120,132),node(b,120,132))
    assert label(ch[0])==label(ch[1])==y
    root=merge(H,132,8,0,a,b)
    return Key(root,ch,raw,(l,r),(pre,4*l,3*r,4,1)),win,y
