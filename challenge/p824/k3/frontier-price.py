from math import log2
from fractions import Fraction as F
n,s,extra,h=45,8,4,10
B=145;stride=17;one=2**B-1
at=lambda j,e: B*(j+stride*e)
mask=sum(one<<at(j,e) for j in range(s+1) for e in range(extra+1))
prev=[0]*(n+1); prev[1]=1+(1<<at(1,0))
for level in range(1,h+1):
 cur=[0]*(n+1);cur[1]=1
 if 2**level-1<=extra:cur[1]+=1<<at(1,2**level-1)
 for t in range(2,n+1):cur[t]=sum(prev[j]*prev[t-j] for j in range(1,t))&mask
 prev=cur
a=prev[n]>>at(s,extra)&one
w=[1]
for i in range(n-s):
 w=[sum(w[max(0,j-3):j+1]) for j in range(len(w)+3)]
d=w[55];print('geometry,decorations,bits',a,d,log2(a*d), 'gate room',256-log2(992**2*512*416*16*a*d*128500))
N=2**40+2**32+2**21;P=992**2*512*416
print('mean',N/(16*P),'hash cap',2799*4121//5024-(2314-525),'verifier',2*4+4*12+4*4+55+4*44+4,'build',16*(2*1023+4*2047+1)+15,'wire upper in bits',45*129+4*128)
from math import log1p,exp
positions=992**2*512*416
visits=2**40+2**32+2**21
bank_positions=16*positions
enc=bank_positions*a*d
gate=F(enc*(2**256//(128500*enc)),2**256)
p0=exp(visits*log1p(-1/bank_positions))
p2=p0*visits*(visits-1)/(2*(bank_positions-1)**2)
print('two visits, required conditional exponent',p2,127+log2(float(gate)*p2))
assert a==9479500464485683230263808 and d==1100069396653853657564
