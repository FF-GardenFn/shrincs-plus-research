"""Three-bank shifts with changing edge alphabet. A bank stores the last label
written to it; actual reachable owner counts vary with the widths written."""
from k2_opt import *
def main():
    rng=random.Random(475);d0=3;m=3
    opts={d:LIB[d][0]+LIB[d][1]+EX.get(d,[]) for d in range(1,6)}
    def make(d,g,t):
        j=int(g)
        # Presets in order of approximate work, variable guard and subtree costs.
        bank=sorted(LIB[d][j],key=lambda x:cost(x)[1])
        return bank[round(t*(len(bank)-1))]
    initial=set()
    periods=[(2,3,3),(2,3,4),(2,2,4),(1,3,4),(2,2,3),(3,3,3),(1,4,4),
             (2,4,3),(2,3,3,3),(2,4,4),(2,3,4,3),(1,3,5)]
    for ds,k,j,t in product(periods,[2,3,4,5,6],[0,1,2,3,5],[0,.5,1]):
        for n in range(12,21):
            pos=places(n,j)
            sh=[make(ds[i%len(ds)],i in pos,t) for i in range(n-1)]
            for term in [TERM[1],TERM[2],F]:
                c=Case(d0,m,k,tuple(sh+[term]))
                if valid(c):initial.add(c)
    cache={};score(initial,cache)
    seeds=sorted(initial,key=lambda c:(cache[c],c),reverse=True)[:12]
    terms=[TERM[1],TERM[2],F,((9,11,15),13,True),((7,8,9,12),13,True)]
    for iter in range(8):
        new=set(seeds)
        for c in seeds:
            n=len(c.shapes);sched=c.ins or (2,)*(n-1)
            for i in range(n):
                old=c.shapes[i];d=len(old[0])-old[2]
                for sh in ((opts[d]+[make(t,g,.5) for t in (1,2,3,4) if t!=d for g in (0,1)]) if i<n-1 else terms):
                    cc=c._replace(shapes=c.shapes[:i]+(sh,)+c.shapes[i+1:])
                    if valid(cc): new.add(cc)
            for i,v in product(range(n-1),range(3)):
                ins=sched[:i]+(v,)+sched[i+1:]
                cc=c._replace(ins=ins if min(ins)<2 else ())
                if valid(cc):new.add(cc)
            for k in range(max(1,c.k-1),min(7,c.k+1)+1):
                cc=c._replace(k=k)
                if valid(cc):new.add(cc)
            for _ in range(100):
                l=list(c.shapes)
                for i in rng.sample(range(n-1),2):
                    d=len(l[i][0])-l[i][2]
                    if rng.random()<.3:d=rng.choice([2,3,4])
                    l[i]=rng.choice(opts[d])
                cc=c._replace(shapes=tuple(l))
                if valid(cc):new.add(cc)
        score(new,cache);prop=sorted(new,key=lambda c:(cache[c],c),reverse=True)
        seeds=prop[:6];bk={(c.k,len(c.shapes)) for c in seeds}
        for c in prop:
            key=c.k,len(c.shapes)
            if key not in bk:seeds.append(c);bk.add(key)
            if len(seeds)>=10:break
        print('iteration',iter,len(cache),cache[seeds[0]],costs(seeds[0])[:4],flush=True)
    out=sorted(cache.items(),key=lambda p:(p[1],p[0]),reverse=True)
    print('best',out[0],flush=True)
    (TMP/'mixed-all.pkl').write_bytes(pickle.dumps(set(cache)))
    (TMP/'mixed.pkl').write_bytes(pickle.dumps(out[:200]))
if __name__=='__main__':main()
