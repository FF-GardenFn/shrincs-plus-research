"""124-bit quotient field over six aligned buckets of eight. No secret input is used."""
import math,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'wct42'));from wire import base_fields,base_wire
SIZE=3450;BASE=3453;AT=3434;V=495;N=8;RAD=(702,153,153,153,153,153);CAP=math.prod(RAD)
LEGACY_F=55_000_000;LEGACY_H=10_000_000
def pack(y):
    if len(y)!=BASE:return None
    rank=lows=0
    for j,(v,r)in enumerate(zip(base_fields(y),RAD,strict=True)):
        hi=v>>16
        if hi>=r:return None
        rank=rank*r+hi;lows|=((v>>3)&8191)<<(13*j)
    return y[:AT]+((y[AT]&15)|(rank<<4)|(lows<<50)).to_bytes(16,'little')
def starts(x):
    if len(x)!=SIZE:return None
    u=int.from_bytes(x[AT:],'little');rank=(u>>4)&((1<<46)-1)
    if rank>=CAP:return None
    a=[0]*6
    for j in range(5,-1,-1):
        rank,d=divmod(rank,RAD[j]);a[j]=(d<<16)|(((u>>(50+13*j))&8191)<<3)
    assert rank==0
    return tuple(a)
def lift(x,c):
    s=starts(x)
    if s is None or len(c)!=6 or any(not a<=n<a+8 for a,n in zip(s,c,strict=True)):return None
    y=base_wire(x[:AT+1],c)
    assert pack(y)==x
    return y
