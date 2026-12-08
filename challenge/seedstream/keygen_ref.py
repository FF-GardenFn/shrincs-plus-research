"""Independent top-tree key generation; validates the pool bit ordering end to end."""
from hashlib import sha256
from struct import pack
from entropy import group
from seedwire import W,L,LEAVES
MASK64=2**64-1
def keygen(sk):
    if len(sk)!=32:raise ValueError('need 32 bytes')
    n=L[3];width=W[3];nodes=[];blocks=0;transcript=sha256()
    def answer(q):
        nonlocal blocks
        blocks+=len(q)//64;transcript.update(len(q).to_bytes(4,'little'));transcript.update(q)
        return sha256(q).digest()
    def hash_words(xs,b):
        q=pack('<'+'Q'*len(xs),*xs)
        return int.from_bytes(answer(q),'little')%2**b
    def halves(x):return (x&MASK64,(x>>64)&MASK64)
    for leaf in range(LEAVES[3]):
        head=3<<8|leaf<<12;ends=[]
        for j,x in enumerate(group('wots',3,leaf,0,sk[:16],answer)):
            for k in range(width-1):
                x=hash_words((24|head|j<<24|k<<32,0,*halves(x),0,0,x>>128,0),129)
            ends.append(x)
        frame=[28|head,0]+[u for x in ends for u in halves(x)]+[0]*(46-2*n)
        frame[46]=sum((x>>128)<<j for j,x in enumerate(ends))
        nodes.append(hash_words(frame,128))
    height=0
    while len(nodes)>1:
        height+=1; nxt=[]
        for j in range(0,len(nodes),2):
            if j+1==len(nodes):nxt.append(nodes[j]);continue
            nxt.append(hash_words((32|3<<8|height<<12|(j//2)<<16,0,*halves(nodes[j]),*halves(nodes[j+1]),0,0),128))
        nodes=nxt
    return nodes[0].to_bytes(16,'little'),blocks,transcript.hexdigest()
