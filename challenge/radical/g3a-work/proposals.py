from coupling import *
D={}
for S in (39,40):
    A=types({i:len(words(SO[0],i)) for i in range(28)},S)
    support=(0,3,5,7,8,9) if S==39 else (0,3,5,7,8,9,10)
    best=[]
    for probs in ([(23,71,177,150,200,379),(25,75,180,150,200,370),(25,75,175,150,200,375),
                   (25,72,178,145,200,380),(24,70,178,150,200,378)] if S==39 else
                  [(21,65,158,140,187,255,174),(23,69,160,142,184,255,167),(24,76,160,145,190,245,160)]):
        d=dict(zip(support,probs));p=feasible(A,types(d))
        print(S,d,p,flush=True)
        if p:best.append(d)
    if best:D[S]=best[0]
if len(D)==2:
    import json
    from pathlib import Path
    (Path(__file__).parent/'surrogates.json').write_text(json.dumps(D)+'\n')
