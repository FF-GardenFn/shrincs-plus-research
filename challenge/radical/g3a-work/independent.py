"""Direct physical lower check for unpooled neighbours. No BU or rare cells."""
from neighbourhood import calc_params, grid, HERE
from lower import layer, nextrow, b16
from coverage import *
from math import log2
import json

def main():
    out={};p=masses(LIFE,up=False,n=24)
    for cfg in grid():
        if max(cfg[4][0]+cfg[4][1])!=1 or repr(cfg) in out:continue
        s0,so,sg,sl,*_=cfg
        (a,b),_,_,S,g=calc_params(cfg)
        fs=[layer(s0,False)]+[layer(sh,gu) for sh,gu in a]+[layer(sg,True)]+[layer(sh,gu) for sh,gu in b]
        end=layer(sl,True);d=1<<(len(sl[0])-1);total=0
        for q in [16,14,18,15,17,13,19,12,20,11,21,10,22,9,23,8,24]:
            l=[sum(w*end(v,m-v,0) for v,w in enumerate(binrow(d,m)))>>224 for m in range(q+1)]
            A=[l[:z+1] for z in range(q+1)]
            for f in reversed(fs):A=nextrow(q,f,A)
            x=sum(w*sum(y*v for y,v in zip(binrow(2,z),A[z])) for z,w in enumerate(b16(q)))>>448
            total+=x*p[q]>>224
            if g*F(total,U)>ALLOW:break
        out[repr(cfg)]=dict(bytes=S,excluded=g*F(total,U)>ALLOW,partial_margin=log2(ALLOW/(g*F(total,U))))
    print('unpooled',len(out),'physical failures',sum(x['excluded'] for x in out.values()),flush=True)
    (HERE/'unpooled.json').write_text(json.dumps(out,indent=1)+'\n')
if __name__=='__main__':main()
