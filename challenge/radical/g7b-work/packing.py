"""Keep all twelve forest rounds. Price four non-power digest labels and a
simplex of counter quotients. Includes an exact all-message cutoff check."""
from neighbours import *
N=35<<122
def point():
    ranks=[wc(l,w,v) for l,w,v in zip(LG,RG,OLDV)]
    targets=[(N-1)//x for x in ranks]
    # For one position the four WOTS domain slices are independent conditional
    # on construction oracle data. A chunk has failure probability <= 29/100.
    # Prove (1-p)^65536 <= .29 with dyadic upward square-and-multiply.
    x=ceil(U*(10**9-18956),10**9)
    for _ in range(16):x=rnd(x*x)
    assert x*100<29*U
    c=0
    while T*comb(c+3,3)*29**c*(1<<130)>100**c:c+=1
    # Failure if sum floor(ctr/65536) >= c. Else <= c-1.
    states=(1<<64)*comb(c+3,4)
    # Four stripped first path siblings; the 16-bit message carry is from
    # a different sibling. All remaining fields are canonically ranked together.
    space=(35<<123)**136*N**36*ceil(N,1<<16)*prod(ceil(N,t) for t in targets)*(1<<97)*states
    sig=ceil((space-1).bit_length(),8)
    cap=Fraction(1<<14)*Fraction(13866,10000)*prod(Fraction(y,10000) for y in [14900,11847,11696,11852,11468])
    print('labels',targets,'max quotient sum',c-1,'counter bits',bits(states),'bytes',sig,'verify cap',sig*4121//5024,'fixed',3387238,'moment',float(cap),'keygen',355071)
    assert sig==2843 and cap<65536
    # Same counter/label variant, applied to the 11-round line candidate.
    smaller=space//(35<<123)**3
    assert ceil((smaller-1).bit_length(),8)==2795 and 2795*4121//5024==2292
if __name__=='__main__':point()
