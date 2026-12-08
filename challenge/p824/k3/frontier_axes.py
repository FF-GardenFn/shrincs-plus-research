"""Complement the Cartesian screen: all bank sizes for the proposed geometry and
all seed counts even if one holds the closed count at 37 instead of total entries at 45.
"""
from fractions import Fraction as F
from frontier_geometry import gate,words,LOAD,POSITIONS
from math import comb
from exact import power_interval
from frontier_coverage import G,histogram,probability,visit2

def bank(h,b,w):
    return ((2*w+4)*(1<<h)-(w+1))*(1<<b)-1

def main():
    w,v,m=3,55,37;d=words(m,w,v)
    done=0;worst=None;full512=None
    for s in range(1,13):
        h,n,e=10,m+s,12-s;g=G(h,n,s,e)
        if not g:continue
        c=histogram(h,n,s,e,14);p=probability(c,g,m,w,v)
        if s==8:
            for low_w in (0,1):
                for low_v in range(m*low_w+1):
                    enc,_=gate(g,words(m,low_w,low_v),512)
                    pq=probability(c,g,m,low_w,low_v)
                    charge=pq*F(enc,1<<129)*visit2(9)[0]
                    full512=charge if full512 is None else min(full512,charge)
        for b in (range(9) if s==8 else (4,)):
            enc,k=gate(g,d,1<<b);assert k
            ch=p*visit2(b)[0]*F(enc,1<<129);assert ch>1
            done+=1;worst=ch if worst is None else min(worst,ch)
    # Jensen even if the bank alone gets the whole signing budget.
    assert bank(15,4,3)==bank(10,9,3)+1984
    assert min(bank(15,4,3),bank(10,9,3))*(2**128-1)>3744996*2**128
    # The cap-independent floor is independently asserted by --breadth 32.
    capfree=F(2612692556,2*257000)*min(visit2(b)[0] for b in range(9))
    assert capfree>F(1053,1000) and full512>4379
    assert bank(10,9,2)>3744996 and bank(10,10,0)>3744996
    # At e=24 the note's count is 507 but the live child-pair interface needs 506.
    # e>=25 fails even if all four outer joins are free.
    g=G(10,45,8,24);c=histogram(10,45,8,24,12)
    enc,_=gate(g,words(37,3,55),16)
    boundary=probability(c,g,37,3,55)*F(enc,1<<129)*visit2(4)[0]
    assert boundary>1
    def mass(o):
        n=POSITIONS*o
        return F(comb(LOAD,2),n*n)*power_interval(F(n-1,n),LOAD-2,224)[0]
    # P(exactly two) is unimodal in p=1/(P*o). Use the worse endpoint.
    # Worst costs are at w=0,1,5 within the three cap groups. At w<=4 every
    # sum fits the core budget used to certify 20733865327 in frontier-census.tsv.
    all_o=[]
    for low_w,p0 in [(0,F(1,G(10,45,8,4))),(1,F(20733865327,1<<128)),(5,F(2612692556,1<<128))]:
        omax=3744998//((2*low_w+4)*1024-low_w-1)
        score=p0*F(1<<127,257000)*min(mass(1),mass(omax))
        all_o.append((omax,int(1000*score)))
    assert all_o==[(914,1152605),(609,1495),(261,1014)]
    print('arbitrary integer owners: (maximum, raw lower x1000 floor)',all_o)
    print('extra seed-area boundary L=32 raw lower floor',int(boundary))
    print('any caps and sums: <=256 owners raw lower x1000 floor',int(1000*capfree),
          '; eligible 512-owner rows raw lower floor',int(full512))
    print('fixed-closed and owner tests',done,'normalized lower floor',int(worst))
if __name__=='__main__':main()
