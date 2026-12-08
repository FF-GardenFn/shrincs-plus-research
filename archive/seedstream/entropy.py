"""Independent seed derivation; all test vectors use nonsecret fixtures."""
from hashlib import sha256
from struct import pack
from seedwire import L

def group(kind,level,owner,tree,secret,oracle=lambda q:sha256(q).digest()):
    if len(secret)!=16 or not 0<=tree<1<<64:raise ValueError('seed or tree')
    if kind=='bgs' and 0<=level<8 and 0<=owner<(16 if level==0 else 64):
        shift=18; tag=65; n=32 if level==7 else 64
    elif kind=='wots' and 0<=level<4 and 0<=owner<(512,1024,512,384)[level]:
        shift=24; tag=69; n=L[level]
    else: raise ValueError('group')
    blocks=(129*n+255)//256; stream=bytearray()
    for i in range(blocks):
        query=pack('<QQ',tag|(level<<8)|(owner<<12)|(i<<shift),tree)+secret+bytes(32)
        ans=oracle(query)
        if len(ans)!=32:raise ValueError('answer')
        stream.extend(ans)
    word=int.from_bytes(stream,'little')
    return tuple((word>>(129*j))%2**129 for j in range(n))
