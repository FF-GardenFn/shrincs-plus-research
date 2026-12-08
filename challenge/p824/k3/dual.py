"""An integer lower certificate for WOTS chains with balanced or unequal caps.
python3 -B work/dual.py ; --price sets an exact verifier shadow price in signer blocks.
"""
import argparse
from math import comb
from fractions import Fraction as F
from functools import lru_cache
from anatomy import row,D,K,A,B,BK,blocks
@lru_cache(None)
def coeff(l,g,s):
    # For a fixed total g, balancing caps increases EVERY coefficient:
    # U_(a+1)U_(b-1)-U_a U_b = x^(a+1)+...+x^(b-1), b>=a+2.
    # U_k=1+...+x^k. Central coefficient is largest by symmetric unimodality.
    if s<0 or s>g: return 0
    s=min(s,g-s); a,r=divmod(g,l); p=l-r
    return sum((-1)**(i+j)*comb(p,i)*comb(r,j)*comb(s-i*(a+1)-j*(a+2)+l-1,l-1)
               for i in range(min(p,s//(a+1))+1) for j in range(min(r,(s-i*(a+1))//(a+2))+1))


# If a path must succeed (probability >=1-eps), its block costs and its first
# successful fresh searches each cost >=(1-eps) times the corresponding price.
EPS=F(1,2**128); U=B+1

def scores(price, lengths, mass_numerator):
    vals={}
    # Only meaningful complete candidates have means <=B and V<=physical verifier budget.
    # Sentinel represents clipping, never exclusion: min(real cost, sentinel) is still a LB.
    ceiling=U+price*2400
    for n in sorted(set(row.N)):
        for l in lengths:
            frame=(l+3)//4; f=(l+1)//2+frame
            bound=BK if n==416 else B
            # Every key is deterministic-cost up to the optional searches; success probability
            # lets us floor bound/(1-eps), giving the same integer. Give pads free.
            gmax=(bound-(511 if n==416 else 0))//n-f
            if gmax<0: vals[l,n]=ceiling;continue
            gmax=min(gmax,ceiling//n)
            best=ceiling; q=1<<144
            def grind(c): return q//(mass_numerator*c) if c else ceiling
            # Monotone box bound with exact coefficients. Symmetry allows V<=g/2.
            # Restrict V<=2400 since all candidates of interest verify below that.
            def visit(a,b,u,v):
                nonlocal best
                if b<a or v<u or u>b//2:return
                v=min(v,b//2); rank=coeff(l,b,v)
                if n*(a+f)+price*u+grind(rank)>=best:return
                mid=(a+b)//2; sv=min((u+v)//2,mid//2)
                if sv>=u:
                    z=n*(mid+f)+price*sv+grind(coeff(l,mid,sv));best=min(z,best)
                if a==b and u==v:return
                if (b-a)*n>=(v-u)*price and b>a or u==v:
                    visit(a,mid,u,v);visit(mid+1,b,u,v)
                else:
                    k=(u+v)//2;visit(a,b,u,k);visit(a,b,k+1,v)
            # A real feasible point is useful for pruning, but never used as a lower bound separately.
            for g in range(80,gmax+1,40):
                for v in (g//4,g//3,2*g//5,g//2):
                    best=min(best,n*(g+f)+price*v+grind(coeff(l,g,v)))
            visit(0,gmax,0,min(gmax//2,2400));vals[l,n]=best
    return vals

def alloc(vals, ls, total):
    # min-plus convolution; sums <=total allow transfer of chains between layers.
    dp={0:(0,())}
    for n in row.N:
        d={}
        for j,(v,x) in dp.items():
            for l in ls:
                if j+l<=total:
                    cand=(v+vals[l,n],x+(l,));d[j+l]=min(d.get(j+l,cand),cand)
        dp=d
    return min(dp.values())

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--price',type=int,default=750);ap.add_argument('--reference-mass',action='store_true',help='use reference K instead of granting a full 2^-127 per rank');ap.add_argument('--small',action='store_true',help='illustrative lengths 17..28 only');args=ap.parse_args()
    price=args.price; assert price>0; ls=range(17,29) if args.small else range(1,85)
    # With <=87 total and four nonempty layers, no individual length exceeds 84.
    mass=K if args.reference_mass else 1<<17
    vs=scores(price,ls,mass)
    fixed=573214+1+sum((1<<h)-2 for h in row.H)+1/A
    for k in (85,86,87):
        val,x=alloc(vs,ls,k);print('chains <=',k,'minimizing relaxed allocation',x,'weighted integer min',val,'price',price,'mass numerator',mass)
        for sz in (2822,2800,2799):
            # Give away 11 BGS embed frames and all four verifier leaf frames. The
            # signer gets the 41216 embed computations, pad leaves/searches, and
            # top active chain prefix free. Even on signer only ceil(l/4) blocks
            # for a leaf commitment, with no framing overhead. Costs of successful
            # first tag 3 and 4 draws are paid at the per-fresh-query upper mass.
            vmax=blocks(sz)-(1+525-11+4+sum(row.H)-3)
            mean=(val+fixed-41216-price*vmax)*(1-EPS)
            print('  S',sz,'mean >=',int(mean),'contract',B)
            if k<=86 and price==750: assert mean>B
if __name__=='__main__':main()
