"""Paper witnesses for c5cfe450. Run with python3 work/audit.py. Stdlib only."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, prod, comb
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
TREE = HERE.parent / "live-2825/submission/ShrincsGolfCandidate/M167_2832"


def src(name):
    return (TREE / (name + ".lean")).read_text()


def decl(file, symbol):
    return int(re.search(rf"^abbrev {symbol}\s*: Nat := (\d+)\s*(?:--.*)?$", src(file), re.M)[1])


def tab(name,file="Params"):
    s = re.search(rf"^def {name} : Nat → Nat\n((?:  \| .*\n)+)", src(file), re.M)[1]
    v = dict(re.findall(r"\| (\d+|_) => (\d+)", s))
    return [int(v.get(str(i), v["_"])) for i in range(4)]


bw = lambda s: decl("BudgetWitnesses", s)
pa = lambda s: decl("Params", s)
z = Q(bw("ZR_NUM"), bw("ZR_DEN"))
M = pa("HI_A") << pa("LO_A")
K = pa("K_HIT_144")
T = pa("HMSG_T_MSG")
L, W, V, H, live_n, bits = map(tab, ("htL","htW","htV","htHeight","htN","htPrBits"))
inst = prod(live_n)
q2 = 2**64 // pa("BGS_NM")**5
q1 = 2**54 // (31*31*13 * pa("BGS_N0") * pa("BGS_NL"))
msg = Q(inst * 2**50 * pa("BGS_N0") * pa("BGS_NM")**10 * pa("BGS_NL")
        * ((q1*q2)//T) * q2, 2**256)
assert msg == Q(decl("BudgetsInfra", "HMSG_PASS_174"), 2**174)


def up(x, d):
    return Q(ceil(x*d), d)


def show(x, places=6, upper=True):
    scale = 10**places
    v = ceil(x*scale) if upper else (x*scale).__floor__()
    return ("-" if v < 0 else "") + f"{abs(v)//scale}.{abs(v)%scale:0{places}d}"


def geometric(p, step):
    den = 1 - step*(1-p)
    assert den > 0
    return step*p/den


@lru_cache(None)
def power_grid(n):
    # Least outward price on the 1/1024-bit, 10^-9 mantissa grid.
    j, k = divmod(ceil(Q(16*n*1024, bw("BUDGET_SIGN_CERT"))), 1024)
    d = 10**9
    goal = (d**1024) << k
    low, high = d-1, 2*d
    while low+1 < high:
        mid = (low+high)//2
        if mid**1024 < goal:
            low = mid
        else:
            high = mid
    return Q(high<<j, d)


def file_price(label):
    v = Q(bw(label+"_SN") << bw(label+"_IP"), bw(label+"_SD"))
    assert v == power_grid(bw(label+"_N"))
    return v


prefix = file_price("zL3Pre") * z
fts = file_price("zFr")
tblocks = [bw(f"zTr{i}_N") for i in range(4)]
sib = [Q(5017,5000)]*3+[1]


def envelopes(success, capcost, treecost, stale_cost=None):
    # Return cost of finishing the attempt plus coefficient of the retry potential.
    results = []
    for stale in (0,2):
        a,b = Q(1),Q(0)
        for i in (3,2,1,0):
            cost = stale_cost[i] if stale and stale_cost is not None else treecost[i]
            good = (success[i] if i>=stale else capcost[i]) * cost
            bad = sib[i]*capcost[i] / (2**bits[i] if i>=stale else 1)
            a,b = good*a, good*b+bad
        results.append((a,b))
    (a,b),(c,d) = results
    return up(a,10**6), up(b,4*10**9), ceil(c), ceil(d)


def rows(env):
    a,b,c,d = env
    U = [0]*20+[1]
    for j in range(19,-1,-1):
        keep = z*(1-msg+msg*Q(j,live_n[3]))
        assert keep < 1
        mix = a+b*U[j+1]+ Q(j,prod(live_n[1:]))*(c+d*U[j+1])
        U[j] = ceil(z*msg*fts*mix/(1-keep))
        assert z*msg*fts*mix + keep*U[j] <= U[j]
    return U


def baseline():
    assert interval_pow(z,bw("BUDGET_SIGN_CERT"),lower=True)>=2**16
    success = [Q(bw(f"SR{i}_NUM"),bw(f"SR{i}_DEN")) for i in range(4)]
    cp = [file_price(f"zRr{i}") for i in range(4)]
    tr = [file_price(f"zTr{i}") for i in range(4)]
    env = envelopes(success,cp,tr)
    assert env == (Q(2282912911,10**6), Q(78236,4*10**9),93832,866)
    U = rows(env)
    published = re.search(r"def Ujt : Nat → Nat\n((?:  \| .*\n)+)",src("BudgetsSign"))[1]
    assert U == list(map(int,re.findall(r"=> (\d+)",published)))
    assert prefix*U[0] == Q("64401.121841777433160404")
    return {"U":U, "moment":str(prefix*U[0]), "decimal":show(prefix*U[0],18)}


@lru_cache(None)
def rank_count(w, length, total):
    # Count by number j of distinguished digits (w-2) via inclusion/exclusion.
    # B(x)=1+...+x^(w-1). Sum B-absent and exactly-one terms using binomial expansion.
    def bounded(n,s):
        if s<0:
            return 0
        if n==0:
            return int(s==0)
        return sum((-1)**k * comb(n,k) * comb(s-k*w+n-1,n-1)
                   for k in range(min(n,s//w)+1))
    # No linear term in (B-e)^L + L*e*(B-e)^(L-1).
    return sum((-1)**j * (1-j)*comb(length,j) * bounded(length-j,total-j*(w-2))
               for j in range(length+1))


@lru_cache(None)
def constants(i,cut):
    n = rank_count(W[i],L[i],V[i]-cut)
    p = Q(K*n, 2**144)
    carry = M//n
    r = ceil((2*bits[i]*Q(6931471808,10**10))/(p*(2+p)))
    hi = ceil(Q(M,carry<<104))
    sr = up(geometric(p,z),10**7)
    if not cut:
        assert (n,carry,r,hi,sr) == (pa("N_HTX_2" if i==2 else "N_HTX_0"),
            tab("htCarryT")[i],tab("htMaxCtr")[i],tab("htAuth0HiRadix")[i],
            Q(bw(f"SR{i}_NUM"),bw(f"SR{i}_DEN")))
    assert n*carry <= M and n*carry*K < 2**144 and r < 2**24
    barrett=2**175//n
    assert barrett < 2**64 and 2**111 + 2**33*((n>>64)+1) < n and 2*n < 2**128
    return dict(V=V[i]-cut,N=n,p=p,T=carry,cap=r,H=hi,Sr=sr,
                KxT=K*carry, N_ACC=K*n, N_lo=n%(2**64),N_hi=n>>64,
                barrett=hex(barrett),rem_lim=ceil(Q(M,carry)),limit=K*n*carry,
                zR=power_grid(r),zT=power_grid(tblocks[i]+(cut if i==3 else 0)))


A = Q(1,M)+Q(1,2**184)
R = 32768  # includes t=0, whose ordinary spine was paid for already


def hit(k,m,R=R):
    # First input injective. A collision at any nonfinal reduction can repeat a
    # higher input; the union bound gives a uniform fresh-last-row probability.
    return (1-(k-1)*(R+1)*A)*Q((2**120)//m,2**120)


def search(z,k,m):
    return geometric(hit(k,m),z**k)


def interval_pow(x,n,lower=False):
    """Bound x^n by fixed-point binary powering; direction survives every multiply."""
    scale=10**145
    def rounded(a,b):
        return a//b if lower else -(-a//b)
    b=rounded(x.numerator*scale,x.denominator)
    v=scale
    while n:
        if n&1:
            v=rounded(v*b,scale)
        n//=2
        if n:
            b=rounded(b*b,scale)
    return Q(v,scale)


def price_cuts(cuts,lower,mode="uncached"):
    ctrs=[constants(i,c) for i,c in enumerate(cuts)]
    tr=[s["zT"]*(search(z,4,256) if i in lower else 1) for i,s in enumerate(ctrs)]
    cap=[s["zR"] for s in ctrs]
    succ=[s["Sr"] for s in ctrs]
    dirty=tr.copy()
    if mode=="uncached" and 0 in lower:
        # A completed L0 tree may be visited again only after rejection at layer
        # 1. That triple is in dangerL1. On that branch price *every* L0 success
        # at its hard cap, irrespective of whether a given search is a repeat.
        dirty[0]=ctrs[0]["zT"]*interval_pow(z,4*(R-1))
    env=envelopes(succ,cap,tr,dirty)
    U=rows(env)
    moment=prefix*U[0]*search(z,2,161)
    radices=[s["cap"] for s in ctrs]+[ceil(Q(M,T*161*2**96))]+[s["H"] for s in ctrs]+[64]+[146]*5+[136]*166
    P=prod(radices)
    return dict(cuts=cuts,constants=ctrs,env=env,U=U,moment=moment,
                bound=show(moment),headroom=show(65536-moment,upper=False),
                head=radices[:10],small_product=P,unused=Q(2**1336-P,2**1336))


def compare():
    out={}
    for order,lower in ((2,(0,)),(2,(1,)),(3,(0,1))):
        rows_=[price_cuts(c,lower) for c in product(range(order+1),repeat=4) if sum(c)==order]
        assert all(w["unused"]>=0 for w in rows_)
        out[str(lower)]={str(w["cuts"]):w["bound"] for w in sorted(rows_,key=lambda w:w["moment"])}
    return out


def paths():
    # Structural (height,index) tokens; test every permissible leaf, including boundaries.
    info={}
    for layer in range(3):
        h=H[layer]
        mindex=tab("htMerkleOff","Scheme")[layer]+h-2
        info[layer]={"merkle_index":mindex, "raw_offset":15*(pa("N_CHAIN_LIKE")+mindex),
                     "small_index":10+pa("N_CHAIN_LIKE")+mindex}
    src_sibs=[(h,1024//2**h-2) for h in range(5,9)]
    spine={(h,1024//2**h-1) for h in range(5,10)}
    assert src_sibs==[(5,30),(6,14),(7,6),(8,2)]
    hits={}
    for i in range(992):
        assert (i^1)<992
        affected=spine.intersection((h,(i>>h)^1) for h in range(10))
        assert len(affected)==1
        height,idx=affected.pop()
        hits.setdefault(height,[]).append(i)
    assert H[2]==9 and live_n[2]==2**H[2]
    return {"wire":info, "left_inputs":src_sibs, "patched_sibling_height_to_leaf_range":
            {h:[min(v),max(v)+1] for h,v in hits.items()}}


def cum_A(total):
    # Independent half DP; ordinary = no 41 and one = exactly one 41.
    # The zeroth entries of the cumulative table precede the first bracket.
    prev={ (0,0):1 }
    for _ in range(11):
        nxt={}
        for (s,c),v in prev.items():
            for d in range(43):
                idx=(s+d,c+(d==41))
                if idx[1]<=1 and idx[0]<=total:
                    nxt[idx]=nxt.get(idx,0)+v
        prev=nxt
    tab_=[0]
    for s in range(total+1):
        r=total-s
        tab_.append(tab_[-1]+prev.get((s,0),0)*(prev.get((r,0),0)+prev.get((r,1),0)))
        tab_.append(tab_[-1]+prev.get((s,1),0)*prev.get((r,0),0))
    assert tab_[-1]==rank_count(43,22,total)
    return tab_


def tails(nlo):
    lower_trees=sum(prod(live_n[i+1:]) for i in nlo)
    top=interval_pow(1-hit(2,161),R-1)
    assert top < Q(1,2**294)
    livefail=Q(4,2**299)+Q(1,2**146)+Q(1,2**150)
    def bound(r,skipzero,lower=False):
        return lower_trees*interval_pow(1-hit(4,256,r),r-skipzero,lower)
    def minimum(skipzero):
        low,high=1,R
        while low+1<high:
            r=(low+high)//2
            if bound(r,skipzero)+top+livefail <= Q(1,2**128):
                high=r
            else:
                low=r
        # Minimal for this union expression (not a necessary bound on the true failure).
        assert bound(low,skipzero,True) > Q(1,2**128)
        return high
    pad=bound(R,1)+top
    assert pad < Q(1,2**157) and pad+livefail < Q(1,2**145)
    return dict(layer_trees=lower_trees, top_tail_upper=top, all_pad_upper=pad,
                pad_in_units_2m157=show(pad*2**157,12), all_message_upper=pad+livefail,
                min_total_including_fresh_zero=minimum(0), min_total_ignoring_zero=minimum(1))


def security(pad):
    # Bound ALL pre-disclosure candidate input matches at the one queried site.
    # A fixed t has independent collateral/child inputs (unstop the path). The
    # tag-4 planted digest/position tapes are independent after target transport.
    c=Q(1,M)+Q(1,2**179)
    mW=Q(K,2**144)
    assert max(A,mW)+R*A**2 < c
    assert max(A,mW)+256*A**2 < c
    u=Q(decl("OccSummary160","MU_HI_160"),2**160)
    v=Q(decl("MaxFormClosure","M2_LO_CAP_256"),2**256)
    m2=Q(decl("OccSummary160","M2_B6_256"),2**256)
    core=c+msg**2*v/(4*c)+msg*u
    slack=Q(2,2**367)+Q(3,2**160)+Q(1,2**145)+Q(1,2**136)+pad
    s1=(core+Q(2,2**141)+(2**46*m2+slack)/65440)*2**127
    s2=(core+Q(1,2**78)*(Q(1,2**95)+Q(2**127,2**190))+(2**78*m2+slack)/2**95)*2**127
    assert s1<1 and s2<1
    return dict(c=c, row_input_union=R*A**2, base=core, coeff=[s1,s2],
                coeff_upper=[show(x,15) for x in (s1,s2)], margins=[show(1-x,15,False) for x in (s1,s2)])


def inherited_tails(params):
    pop=[prod(live_n[i:]) for i in range(4)]
    fresh=[ceil(Q(inst,2**b)) for b in bits]
    for i,row in enumerate(params):
        assert interval_pow(1-row["p"],row["cap"]) <= Q(1,2**bits[i])
        assert (bits[i]-7)*(pop[i]//32)>=299
    @lru_cache(None)
    def reject_paths(n,j):
        if not n:
            return 1
        return ((19+992*j+fresh[0]+fresh[2]+fresh[3])*reject_paths(n-1,j)
                +fresh[1]*reject_paths(n-1,j+1))
    assert reject_paths(20,0)*2**402 <= (inst-inst//8)**20
    assert Q(7,8)*msg >= Q(7,2**20)
    pr=tab("htPrT")
    assert inst-sum(prod(live_n[:i])*(k-1) for i,k in enumerate(pr)) == pa("M_PR")
    # PRTail thresholds, via the same coarse bounds as BudgetWitnesses:58.
    assert 3*pop[0]*16 <= 15*pr[0]*2**bits[0] and 2*15**11<=16**11 and pr[0]//11>=164
    assert 6*pop[1]<=pr[1]*2**bits[1] and pr[1]>=164
    for i,goal in ((2,164),(3,161)):
        assert comb(pop[i],pr[i])*2**goal <= 2**(bits[i]*pr[i])
    return dict(rejection_bits=bits,weights=fresh,thresholds=pr,M_PR=pa("M_PR"))


def wire_check(S,w,lower):
    head=w["head"]
    old=tab("htMaxCtr")+[pa("AUTH_TOP_HI_RADIX")]+tab("htAuth0HiRadix")+[64]
    assert all(prod(head[:j])>=prod(old[:j]) for j in range(11))  # limb-count upper bounds
    assert w["small_product"] < 2**1336 < 2*w["small_product"]
    assert bw("SMALL_PROD_CERT")==prod(old)*146**5*136**166
    assert head[4]==111 and 111*2**96*T*161<2**128
    inv=pow(T,-1,161)
    assert inv==22 and 2**64%161==121
    for r in range(161):
        for x in range(161):
            d=(inv*(x-r))%161
            assert (T*d+r)%161==x
    for y in [0,1,255,256,M//2,M-2,M-1]:
        q,r=divmod(y,T)
        assert y==T*(161*(q//161)+(inv*((y%161)-r))%161)+r
        assert y==(y//2**120)*2**120 + ((y//256)%2**112)*256+y%256
    lengths=(2565-len(lower),64,28,167)
    assert sum(lengths)==S
    starts=[sum(lengths[:i]) for i in range(4)]
    return dict(regions=lengths,starts=starts,
                bit_offsets_R1_R2_mid_small=[8*starts[1],8*starts[2],8*(starts[2]+12),8*starts[3]],
                packed_top_quotient_limit=ceil(Q(M,T*161)),top_radix=111,
                wide_holes=[paths()["wire"][i]["raw_offset"] for i in lower]+[2565],
                free_percent_lower=show(w["unused"]*100,8,False))


def cycle_ledger(S,cuts,lower):
    # Conservative design allowances (not profiles). Decompress the suffix
    # backwards by runs, four 1-cycle instructions per byte, incl loop branch.
    # Lower values are already zero-holed: before ordering the pair, OR its low
    # word with computedHalf & 255. Mod-161 uses the two limbs (2^64 mod 161=121),
    # four REMU, bounded products, carry and high-limb range check before the join.
    stage=1+49000+1+22+130+495700+1
    assert stage==544855
    vc=544857+4*(S-min(paths()["wire"][i]["raw_offset"] for i in lower))+64+256+16*len(lower)+128
    allowance=4121*S//5024
    assert allowance == 1+525+(4*7+sum(H)-3)+sum(V)-sum(cuts)
    B3=512*(3120+(462+22*130)*42+17*130)+510*(62+130)+120+130
    signbase=1+1+B3+(130160+250*2**26+20*1680000000+55005)+1
    params=[constants(i,c) for i,c in enumerate(cuts)]
    # Enlarged counter ranges still fit stage ceilings for the *old* non-search work.
    for i,v in enumerate(params):
        assert 26500+2+52*v["cap"]+50022+[22000000,22000000,14000000,20000][i] <= [66000000,66000000,61000000,171000000][i]
        assert 186000+2+198*v["cap"]+50022+[150000000,150000000,94000000,150000][i] <= [316000000,316000000,272000000,652000000][i]
    # Up to 20 builds per enabled lower layer; upper join budget includes
    # address setup, XOR, residue compare and branches. 10M covers e.g. <50
    # ordinary capture/dispatch cycles per internal node plus setup/pack.
    extra=(2+20*4*len(lower))*(R-1)
    sc=signbase+300*extra+10**7
    assert sc<2**36 and vc<=200*S
    return dict(verifier=vc,cycle_margin=200*S-vc,verify_comps=allowance,
                compression_numerator_margin=4121*S-5024*allowance,
                verify_cycle_limit=200*S,max_extra_calls_including_top=extra,
                signer= sc,sign_cycle_margin=2**36-sc,untouched_sign_ledger=signbase)


def revised():
    zk=Q(1000028058559687914,10**18)
    assert interval_pow(zk,bw("BUDGET_KEYGEN_CERT"),True) >= 2**16
    kg=up(interval_pow(zk,bw("KEYGEN_COMPS_CERT")),10**9)*search(zk,2,161)
    result={"paths":paths(),"top_factor":search(z,2,161),"lower_factor":search(z,4,256),
            "keygen_moment_upper":kg,"keygen":show(kg),"key_margin":show(65536-kg,6,False),
            "cut_comparison":compare(),"rows":{}}
    result["cut_options"]={i:{j:constants(i,j) for j in range(4)} for i in range(4)}
    result["min_extra_mean_draws_one_cut"]=[show(1/constants(i,1)["p"]-1/constants(i,0)["p"]) for i in range(4)]
    for S,cuts,lower in ((2823,(1,1,0,0),(0,)),(2822,(1,1,0,1),(0,1))):
        w=price_cuts(cuts,lower)
        w["with_cache"]=price_cuts(cuts,lower,"cached")["bound"]
        w["tails"]=tails(lower)
        w["inherited"]=inherited_tails(w["constants"])
        w["wire"]=wire_check(S,w,lower)
        w["cycles"]=cycle_ledger(S,cuts,lower)
        w["security"]=security(w["tails"]["all_pad_upper"])
        w["zTr_blocks"]=[n+(cuts[3] if i==3 else 0) for i,n in enumerate(tblocks)]
        power_ns=[r["cap"] for r in w["constants"]]+w["zTr_blocks"]
        grid=[divmod(ceil(Q(16*n*1024,bw("BUDGET_SIGN_CERT"))),1024) for n in power_ns]
        w["updated_power_witnesses"]=[dict(N=n,IP=j,FA=k,SN=int(power_grid(n)*10**9/(2**j)),SD=10**9)
                                      for n,(j,k) in zip(power_ns,grid)]
        result["rows"][S]=w
    # Optional alternate A split lookup in the mixed 2823 row; no second DP build required.
    result["A418_lookup_entries"]=len(cum_A(418))
    assert len(cum_A(419))==841 and len(cum_A(418))==839
    M589,T589=132<<120,128634
    result["PR589"]={"top_hi_161":ceil(Q(M589,2**96*161*T589)),
                     "top_hi_257":ceil(Q(M589,2**96*257*T589)),"inverse_257":pow(T589,-1,257),
                     "raw_size":2824-3,"allowance":4121*2821//5024,"cycle_deficit":564799-200*2821}
    return result


if __name__ == "__main__":
    live=baseline()  # hard gate before pricing modifications
    print("Live:",live["decimal"])
    report={"live":live,**revised()}
    for S,w in report["rows"].items():
        print(S,"sign <=",w["bound"],"spare >=",w["headroom"],"verify <=",w["cycles"]["verifier"],
              "security coefficients <=",*w["security"]["coeff_upper"])
    print("Keygen <=",report["keygen"])
    (HERE/"witnesses.json").write_text(json.dumps(report,default=str,indent=2)+"\n")
