"""Compact WCT5 encoding: one bit relocation and one moved byte, no hash or secret."""
BASE=3599;SIZE=3598;PAD=3579;TOP=3583;TAIL=3598
def pack(y):
    if len(y)!=BASE:raise ValueError('expected a 3599-byte WCT5 signature')
    x=bytearray(y[:SIZE])
    x[PAD]=(y[PAD]&223)|((y[TOP]&1)<<5);x[TOP]=y[TAIL]
    return bytes(x)
def expand(x):
    if len(x)!=SIZE:raise ValueError('expected 3598 compact bytes')
    y=bytearray(x+bytes([x[TOP]]));y[TOP]=(x[PAD]>>5)&1;y[PAD]&=223
    return bytes(y)
def honest_domain(y):
    return len(y)==BASE and y[TOP]<2 and y[PAD]&32==0
