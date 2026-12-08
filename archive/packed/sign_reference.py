"""Independent, stateless W2 key generation and signing followed by the public packing rule.

A stack holds at most one node per tree height. This module does not invoke or read an RV image.
Use public synthetic inputs only; this research implementation is not a wallet.
"""
import argparse,hashlib,json
from pathlib import Path
from codec import *
class Tree:
    def __init__(self,target,height,parent):
        self.target,self.height,self.parent=target,height,parent
        self.stack={};self.path=[None]*height
    def insert(self,idx,node):
        h=0
        while True:
            if h<self.height and idx==(self.target>>h)^1:self.path[h]=node
            if h not in self.stack: self.stack[h]=node;break
            assert idx&1
            left=self.stack.pop(h);idx//=2;h+=1;node=self.parent(h,idx,left,node)
    def result(self):
        assert set(self.stack)=={self.height} and all(p is not None for p in self.path)
        return self.stack[self.height],b''.join(self.path)
def wots_leaf(H,sk,layer,tree,leaf,chosen):
    tips=[];facts=[]
    for pair in range(10):
        seed=query(H,addr(3,layer,tree,leaf,pair),sk)
        for side in (0,1):
            j=pair*2+side;node=seed[side*16:(side+1)*16];at=None if chosen is None else chosen[j]
            # Store a chain opening at exactly the selected step, including endpoints.
            for step in range(63):
                if at==step:facts.append(node)
                node=query(H,addr(4,layer,tree,leaf,j,step),node)[:16]
            if at==63:facts.append(node)
            tips.append(node)
    return query(H,addr(5,layer,tree,leaf),b''.join(tips))[:16],b''.join(facts)
def xmss(H,sk,layer,tree,leaf,ds):
    h=HEIGHTS[layer];merkle=Tree(leaf,h,lambda h,i,a,b:query(H,addr(6,layer,tree,h,i),a+b)[:16]);opening=None
    for i in range(1<<h):
        node,vals=wots_leaf(H,sk,layer,tree,i,ds if i==leaf else None)
        if i==leaf:opening=vals
        merkle.insert(i,node)
    rt,path=merkle.result()
    return rt,opening+path
def keygen(H,sk):
    if len(sk)!=32:raise ValueError('seed length')
    return xmss(H,sk,4,0,0,None)[0]
def sign(H,sk,m):
    if len(sk)!=32 or len(m)!=32:raise ValueError('key/message length')
    r=num(H(bytes([1])+bytes(7)+sk+m+bytes(56))[:17])&mask(134)
    ok=first(0,TPOW,lambda c:msg_digest(H,m,r,c),pow_good)
    if ok is None:return None
    p,d=ok;pos=position(d);words=struct.unpack('<2Q',d[16:])
    roots=[];nodes=bytearray()
    for t in range(8):
        i=(words[t//4]>>(14*(t%4)))&16383
        merkle=Tree(i,14,lambda h,j,a,b:query(H,addr(10,0,pos,t,h,j),a+b)[:16]);opening=None
        for pair in range(8192):
            sec=query(H,addr(8,0,pos,t,pair),sk)
            for side in (0,1):
                idx=2*pair+side;skval=sec[side*16:(side+1)*16]
                if idx==i:opening=skval
                merkle.insert(idx,query(H,addr(9,0,pos,t,idx),skval)[:16])
        root,path=merkle.result();nodes.extend(opening+path);roots.append(root)
    root=query(H,addr(11,0,pos),b''.join(roots))[:16];ws=[]
    for l,h in enumerate(HEIGHTS):
        tree=pos>>h;leaf=pos&mask(h)
        ok=first(0,TWOTS,lambda c:d_w(H,l,tree,leaf,root,c),lambda d:digits(d) is not None)
        if ok is None:return None
        ctr,dg=ok;ds=digits(dg);root,layer=xmss(H,sk,l,tree,leaf,ds)
        ws.append(ctr);nodes.extend(layer);pos=tree
    return assemble(r,p,ws,bytes(nodes))
def compact_sign(H,sk,m):
    y=sign(H,sk,m)
    return None if y is None else encode(y)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--receipt',type=Path);args=ap.parse_args()
    root=Path(__file__).resolve().parent;target=json.loads((root/'vectors/receipt.json').read_text())['vectors'];data={}
    for n,v in target.items():
        sk=bytes.fromhex(v['key']);m=bytes.fromhex(v['message']);k=Oracle();pk=keygen(k,sk);h=Oracle();sig=sign(h,sk,m)
        assert pk.hex()==v['public_key'] and sig==(root/'vectors'/(n+'.w2.sig')).read_bytes()
        z=encode(sig);assert z==(root/'vectors'/(n+'.sig')).read_bytes()
        for field,oracle in [('keygen',k),('sign',h)]:
            t=v['traces'][field];assert (oracle.calls,oracle.blocks)==(t['calls'],t['compressions'])
        data[n]={f:{'h_calls':o.calls,'compressions':o.blocks,'query_sha256':o.trace.hexdigest()} for f,o in [('keygen',k),('sign',h)]}
        data[n]['public_key']=pk.hex();data[n]['signature_sha256']=hashlib.sha256(z).hexdigest()
    res={'official_checker':False,'reference_has_no_RV_dependency':True,'vectors':data}
    if args.receipt:args.receipt.write_text(json.dumps(res,indent=2)+'\n')
    print(json.dumps(res,indent=2))
if __name__=='__main__':main()
