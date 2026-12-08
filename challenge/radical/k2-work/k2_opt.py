"""Finite coordinate/route search. A conditional score only prioritizes cases.
Independent rigorous physical lower/upper calculations are in k2_bounds.py."""
from k2_grid import *
from line_model import OLD
import pickle,random
CEIL=646493
EX={
3: [((9,9,7),10,False),((8,8,6),9,False),((7,8,5),8,False),((8,6,4),8,False),
    ((6,7,3),8,False),((7,6,3),8,False),((8,6,2),7,False),((6,6,2),7,False),
    ((8,7,5,8),10,True),((8,6,3,8),9,True),((7,6,3,7),8,True)],
4: [R0,((6,8,9,5),11,False),((8,8,7,4),11,False),((7,7,6,4),10,False),
    ((7,7,7,4),10,False),((6,7,6,4),9,False),((6,6,6,3),8,False),
    ((6,8,7,4,7),11,True),((5,6,6,4,7),10,True),((6,6,5,4,6),10,True)]
}
def kk(c,base=7):
    return tuple(max(base,16) if (1<<c.k)<=4 and i==0 else base for i in range(len(c.shapes)))
def valid(c):
    nf,v,b,S,g,k,D=costs(c)
    return nf<=51 and v<=491 and b<=CEIL and k*D<=1<<203
def score(cases,cache):
    todo=sorted(set(cases)-cache.keys())
    for i in range(0,len(todo),1800):
        chunk=todo[i:i+1800]
        vals=evaluate([(c,'phys',kk(c),17,0,15,15) for c in chunk])
        cache.update((c,-log2(max(v[0],2**-224))) for c,v in zip(chunk,vals))
def search():
    rng=random.Random(3744996)
    grid=pickle.loads((TMP/'grid.pkl').read_bytes())
    output={}; all_checked=set()
    for d,m in [(3,3),(4,2)]:
        basic=LIB[d][0]+LIB[d][1]+EX[d]
        terms=[F,TERM[2],TERM[1],((8,9,13),12,True),((8,8,10),10,True),((10,12,18),16,True),((8,10,10,12),14,True)]
        starts=[c for _,c in grid[d,m][:40]]
        for k,n,ng,dt in product(range(1,8),range(10,18),range(4),(1,2,3)):
            for gl,gd in zip(LIB[d][0],LIB[d][1]):
                ss=[gl]*(n-1)+[TERM[dt]]
                for i in places(n,ng):ss[i]=gd
                c=Case(d,m,k,tuple(ss))
                if k<=d*m and valid(c):starts.append(c)
        cache={};score(starts,cache)
        seeds=sorted(set(starts),key=lambda c:(cache[c],c),reverse=True)[:9]
        for iteration in range(8):
            new=set(seeds)
            for c in seeds:
                n=len(c.shapes); sched=c.ins or (m-1,)*(n-1)
                for i in range(n):
                    for s in (basic if i<n-1 else terms):
                        cc=c._replace(shapes=c.shapes[:i]+(s,)+c.shapes[i+1:])
                        if valid(cc):new.add(cc)
                for i in range(n-1):
                    for v in range(m):
                        ins=sched[:i]+(v,)+sched[i+1:]
                        cc=c._replace(ins=ins if min(ins)<m-1 else ())
                        if valid(cc):new.add(cc)
                for k in range(max(1,c.k-2),min(m*d,c.k+2)+1):
                    cc=c._replace(k=k)
                    if valid(cc):new.add(cc)
                for _ in range(45):
                    l=list(c.shapes)
                    for i in rng.sample(range(n),2):l[i]=rng.choice(basic if i<n-1 else terms)
                    cc=c._replace(shapes=tuple(l))
                    if valid(cc):new.add(cc)
            score(new,cache)
            prop=sorted(new,key=lambda c:(cache[c],c),reverse=True)
            seeds=prop[:4];buckets={ (c.k,len(c.shapes),bool(c.ins)) for c in seeds}
            for c in prop:
                code=(c.k,len(c.shapes),bool(c.ins))
                if code not in buckets:seeds.append(c);buckets.add(code)
                if len(seeds)==9:break
            print('iteration',d,m,iteration,len(cache),cache[seeds[0]],costs(seeds[0])[:4],flush=True)
        all_checked.update(cache);(TMP/'opt-all.pkl').write_bytes(pickle.dumps(all_checked))
        output[d,m]=sorted(cache.items(),key=lambda p:(p[1],p[0]),reverse=True)[:150]
        print('best',d,m,output[d,m][:1],flush=True)
        (TMP/'opt.pkl').write_bytes(pickle.dumps(output))
if __name__=='__main__':search()
