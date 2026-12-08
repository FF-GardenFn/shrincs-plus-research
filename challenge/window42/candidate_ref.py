"""Public SHA-256 reference. Sign once, then transmit counter quotients; integrate retries into verification."""
from codec import V,SIZE,AT,N,pack,starts,lift,LEGACY_F,LEGACY_H,base_wire
from reference import Oracle,le,num,LO,tree,circuit,coordinates,msg_hash,wots_hash,unrank,verify_tree,keygen
def gate(d):
    ds=[]
    for v in (d&((1<<64)-1),(d>>64)&((1<<64)-1)):
        if v>=72**10:return None
        for _ in range(10):v,t=divmod(v,72);ds.append(t)
    return ds if sum(ds)==V else None
def first(H,lo,hi,frame,decode):
    for i in range(lo,hi):
        d=decode(frame(H,i))
        if d is not None:return i,d
    return None
def legacy_sign(H,sk,m):
    if len(sk)!=32 or len(m)!=32:raise ValueError('fixed sizes')
    seed=sk[16:];r=H(le(2,8)+sk[:16]+m+bytes(8))&LO
    v=first(H,0,LEGACY_F,lambda h,i:msg_hash(h,r,m,i),coordinates)
    if v is None:return None
    f,(pos,cs)=v;roots=[];nodes=[];ct=[]
    for j,(idx,k) in enumerate(cs):
        rt,auth,chain=tree(H,True,seed,j,pos,9,idx,unrank(k));roots.append(rt);nodes+=chain+auth
    rt=circuit(H,6,0,pos,0,0,0,roots,2)
    for l,hgt in enumerate([9,9,8,8,8]):
        tr,lf=divmod(pos,2**hgt)
        v=first(H,0,LEGACY_H,lambda h,i:wots_hash(h,l,tr,lf,i,rt),gate)
        if v is None:return None
        ctr,ds=v;ct.append(ctr)
        rt,auth,chain=tree(H,False,seed,l,tr,hgt,lf,ds);nodes+=chain+auth;pos=tr
    assert len(nodes)==212 and pos==0
    pref=le(r,16)+b''.join(le(n&LO,16) for n in nodes)+le(sum((n>>128)<<j for j,n in enumerate(nodes)),27)
    return base_wire(pref,[f,*ct])
def sign(H,sk,m):
    y=legacy_sign(H,sk,m)
    return None if y is None else pack(y)
def verification(H,pk,m,x):
    if len(pk)!=16 or len(m)!=32 or (ss:=starts(x)) is None:return False,None
    nodes=[num(x[16+16*i:32+16*i])|(((x[3408+i//8]>>(i%8))&1)<<128)for i in range(212)]
    r=num(x[:16]);v=first(H,ss[0],ss[0]+N,lambda h,i:msg_hash(h,r,m,i),coordinates)
    if v is None:return False,None
    c,(pos,cs)=v;ct=[c];roots=[]
    for j,(idx,k)in enumerate(cs):
        s=14*j;roots.append(verify_tree(H,True,j,pos,idx,unrank(k),nodes[s:s+5],nodes[s+5:s+14]))
    root=circuit(H,6,0,pos,0,0,0,roots,2);s=70
    for l,hgt in enumerate([9,9,8,8,8]):
        tr,lf=divmod(pos,2**hgt);b=ss[l+1]
        v=first(H,b,b+N,lambda h,i:wots_hash(h,l,tr,lf,i,root),gate)
        if v is None:return False,None
        c,ds=v;ct.append(c)
        root=verify_tree(H,False,l,tr,lf,ds,nodes[s:s+20],nodes[s+20:s+20+hgt]);s+=20+hgt;pos=tr
    assert s==212 and pos==0
    return le(root&LO,16)==pk,lift(x,ct)
def verify(H,pk,m,x):return verification(H,pk,m,x)[0]
