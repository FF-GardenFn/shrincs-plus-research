"""python3 -B work/candidates.py [--exact]. Sized *hypotheses* and first fatal tests.
Sizes are ceil(log_256 of the rectangular alphabet), allowing a perfect codec.
A subset codec, different coverage law, or non-WOTS authentication primitive is not
ruled out by a rectangular-field count. No new disqualified image is cost-certified.
"""
import argparse
from math import comb,prod,ceil
from fractions import Fraction as F
from anatomy import A,B,BK,J,K,LIMIT,M,R,S,V,blocks,dec,row,shares,minsize
from hunt import ranks, power_interval

def bytes_for(volume):
    volume=F(volume); bits=(ceil(volume)-1).bit_length();return (bits+7)//8

def rect(m,ordinary,wide):
    # 35 full, 2 shortened and 5 quotient fields. Four tag-4 target radices held
    # fixed in the security-bit counterfactual; actual ceil, not log subtraction.
    cd=lambda t:ceil(F(m,t))
    return 2**96*prod(row.MAIN.caps)*ordinary**129*wide**5*m**35*cd(256)**2*cd(161*row.TMSG)*prod(cd(t) for t in row.MAIN.carry)

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--exact',action='store_true');args=ap.parse_args();show=str if args.exact else dec
    x=rect(M,2*M,146<<121); assert bytes_for(x)==2822
    factor=136<<121
    print('ideal rectangular packing bits, bytes', (x-1).bit_length(),bytes_for(x),'ordinary chain / two:',bytes_for(F(x,factor)),bytes_for(F(x,factor**2)))
    # General field floor. Fresh WOTS acceptance h*T<=1; if cap<T and T>=2,
    # its failure is >= (1-1/T)^(T-1)>1/4, contrary to the per-layer tails.
    # Therefore cap*ceil(M/T)>=M. Allow even the 5 wider slots and all ordinary
    # slots the minimum 128-bit seed width. Quotients rounded DOWN here favor
    # the candidate. At R single-sided trials every m>=R+1 has chance at most
    # R*(1/(R+1)+1/2^120) of a match (fixed final marginal, union, no iid claim).
    rr=row.TRIALS; assert rr*(F(1,rr+1)+F(1,1<<120))<1-F(1,2**128)
    floor=F((1<<128)**134*M**42*(1<<96),row.TMSG*rr**3)
    assert 256**2815<floor<=256**2816
    # Tighter if all the named rectangular reduction widths are retained.
    fixed_width=floor*F(136,128)**129*F(146,128)**5
    print('field-volume byte floor (generous / named widths)',bytes_for(floor),bytes_for(fixed_width))
    # With a fixed left half, a NEW terminal output hits a residue with probability
    # <=1/m+2^-120 (condition on its high word). A repeated miss cannot be a hit.
    # Thus even the best possible geometry has failure >=(1-1/m-2^-120)^R.
    # The paper's all-key SUM, not a presumed independence between trees, must fit.
    maxmods=[]
    for nt in (211288064,212992,1):
        for mm in range(200,401):
            if nt*power_interval(1-F(1,mm)-F(1,1<<120),rr,320)[0]>F(1,1<<157): break
        else:raise AssertionError('extend modulus range')
        maxmods.append(mm-1)
    assert maxmods==[256,271,301]
    w1=floor*F(rr**3,prod(maxmods));w2=fixed_width*F(rr**3,prod(maxmods));assert bytes_for(w1)==2819 and bytes_for(w2)==2820
    print('necessary individual modulus ceilings',maxmods,'joint gain factor <=',show(F(prod(maxmods),256**2*161)), 'floors',bytes_for(w1),bytes_for(w2))
    # Remove R altogether. Even if every counted block were a fresh terminal
    # trial in this one layer, E[trials]<=B (top: BK) by Jensen. Conditional on
    # the fixed left half, the first match must occur on a fresh right-side
    # oracle word; summing its hit indicator over adaptive probes costs <=q E[T].
    # Lower trees have disjoint addresses; replays cannot create a first match.
    for budget in (B,BK):assert budget*(F(1,budget+1)+F(1,1<<120))<1-F(1,2**128)
    nocap=fixed_width*F(rr**3,B**2*BK);assert bytes_for(nocap)==2815
    print('unlimited scans, named widths, whole moment budgets for each search: floor',bytes_for(nocap))
    print('full Merkle equality at one pad: success <=',show(rr*F(J['atom'])), '; any 3 independent fixed-side agreements total moduli <=',rr**3,'vs existing',161*256**2)
    # Dropping each AUTH level also loses any pad relation in that now-full tree.
    for i,cost in enumerate((452416,452416,284160,151488)):
        loss=(256,256,1)[i] if i<3 else F(ceil(F(M,row.TMSG)),ceil(F(M,161*row.TMSG))); sz=bytes_for(F(x*loss,M));print('one fewer level',i,'bytes',sz,'ordinary KG, SG/full build, VF deltas',-cost if i==3 else 0,-cost,-1,'cap',blocks(sz),'pad trial delta',(-4,-4,0,-2)[i],'per old tweak')
    # Terminal still has four leaves but no secret guard witness. Even with its
    # starting vertex freely public, a 171-word fixed-sum rank on two chains
    # forces E,cap0,cap1>=170. This deliberately favors the putative replacement.
    forest_sz=bytes_for(F(x,146<<121)); terminal=340+170+2;terminal_sign=256*(4*170+2*170+3)
    print('terminal only: bytes',forest_sz,'KG delta 0, admitted SG delta',terminal_sign-43264,'VF',V+terminal-49,'cap',blocks(forest_sz),'cycle ceiling',200*forest_sz)
    # Same byte saving with a different primitive: a revealed PAIR seed for two
    # WOTS starting values. Only useful when both digits are w-1. Exact union of
    # disjoint-coordinate-pair events, not independence between events.
    for i in (0,2):
        l,w,v=row.L[i],row.W[i],row.MAIN.v[i];N=ranks(l,w)[v]; n=0
        for j in range(1,l//2+1):
            k=v-2*j*(w-1)
            if k<0:break
            n+=(-1)**(j-1)*comb(l//2,j)*ranks(l-2*j,w)[k]
        h=F(K*n,1<<144);sz=bytes_for(F(x*(1<<128),factor**2));assert (1-F(1,2**128))/h>B
        # One proposed pair-expander per pair, supplied with half a PRF as a local
        # 128-bit seed (and a separate seed for a singleton). Each verifier expands
        # exactly the chosen pair. Require a canonical choice if several qualify.
        groups=(l+1)//2; extra=(groups+1)//2+l//2-groups
        print('paired start',i,'ranks',n,'mean draws >= success/h, 1/h=',show(1/h),'initial leaf delta',extra,'SG full-build delta',extra*row.N[i],'KG if at top',extra*416 if i==0 else 0,'VF +1; bytes',sz)
    # Free wrappers: 1 path embed in each nonterminal owner, 16*16 + 10*256*16
    # in the signing DAG. All other sites unchanged for this *optimistic credit*.
    print('remove 11 embeds alone: S',S,'VF',V-11,'budget-only floor',minsize(V-11),'SG/admission -41216, KG 0')
    print('shorten pad leaf frame 6→1: full path KG -480, SG -800, VF 0; wire 0 B')
    print('recompute arbitrary other label with one of 32768 trials: <=',show(rr*F(J['atom'])), '; compute BGS root for all other WOTS0 leaves:',991*573214,'extra sign blocks')
    # Trial at every leaf, binary list merge; K=64 equals 6 matched bits. Test
    # before relying on the chance of list survival. Even granting a ONE-block
    # auxiliary frame rather than a six-block rehash for each extra leaf variant.
    min_kg=392639+416*63;sg_extra=sum(row.N)*63
    # Replace the old three residues; matching the quotient mod 64 at the top
    # (not y mod 64) avoids the gcd(64,128500) loss. Four 6-bit boundary nonces.
    # Exact optimized frame count for 33 previously ordinary HT Merkle slots,
    # the four auth0 values (T_A odd and T_B odd), and top quotient. For auth0
    # CRT gives an extra factor 64. Recompute each ceiling and keep BGS nodes.
    nm=2**96*prod(row.MAIN.caps)*(2*M)**129*(146<<121)**5*M**4*(M//64)**33
    nm*=ceil(F(M,row.TMSG*64))*prod(ceil(F(M,t*64)) for t in row.MAIN.carry)*64**4
    print('64 leaf variants: nominal bytes',bytes_for(nm),'extra builds KG >=',416*63,'SG >=',sg_extra,'before list joins; KG base lower',min_kg,'VF +0 if tweak fits old header')
    assert min_kg*(1-F(1,2**128))>BK
    # Site-rate relaxation for a 126-bit contract. Halve seed output projection
    # too; raw 128-bit starting values would no longer fit. Fixed T and K retain
    # the tag-4 acceptance/mass. This is a price, not a runnable qualifying row.
    relaxed=rect(M//2,M,146<<120);assert bytes_for(relaxed)==2800
    print('one security bit: ideal field bits/bytes',(relaxed-1).bit_length(),bytes_for(relaxed),'new normalized coefficients (ceiling 2):',*[show(sum(d.values())+d['non-message site']-d['clean pair']/2) for d in shares()],'VF still',V,'allowed',blocks(2800))
    small=next(shares());print('salt 96→48 saves 6 bytes; inherited small-Q quadratic alone =',show(small['early quadratic']*2**96),'allowances')
if __name__=='__main__':main()
