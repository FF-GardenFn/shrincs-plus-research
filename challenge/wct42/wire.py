"""WCT5-H42 rank format. The first 27,476 bits are byte-for-byte original."""
from math import prod
BASE=3453;SIZE=3452;AT=3434
RADICES=(47,8,8,7,7,7)
LOW=1<<20;MASK=LOW-1;CAP=prod(RADICES)
assert CAP==1_031_744 and CAP<=1<<20
def base_fields(y):
    if len(y)!=BASE:raise ValueError('original size')
    return (int.from_bytes(y[AT:AT+4],'little')>>4,*(int.from_bytes(y[3438+3*j:3441+3*j],'little') for j in range(5)))
def base_wire(prefix,cs):
    if len(prefix)!=AT+1 or len(cs)!=6 or not 0<=cs[0]<1<<28 or any(not 0<=n<1<<24 for n in cs[1:]):raise ValueError('original fields')
    return prefix[:AT]+((prefix[AT]&15)|(cs[0]<<4)).to_bytes(4,'little')+b''.join(c.to_bytes(3,'little') for c in cs[1:])
def pack(y):
    if len(y)!=BASE:return None
    rank=lows=0
    for j,(c,b) in enumerate(zip(base_fields(y),RADICES,strict=True)):
        hi=c>>20
        if hi>=b:return None
        rank=rank*b+hi;lows|=(c&MASK)<<(20*j)
    tail=(y[AT]&15)|(rank<<4)|(lows<<24)
    return y[:AT]+tail.to_bytes(SIZE-AT,'little')
def expand(x):
    if len(x)!=SIZE:return None
    tail=int.from_bytes(x[AT:],'little');rank=(tail>>4)&((1<<20)-1)
    if rank>=CAP:return None
    cs=[0]*6
    for j in range(5,-1,-1):
        rank,hi=divmod(rank,RADICES[j]);cs[j]=(hi<<20)|((tail>>(24+20*j))&MASK)
    assert rank==0
    return base_wire(x[:AT+1],cs)
