"""Generate two small addition-chain proofs using only the Lean kernel's integer arithmetic."""
from pathlib import Path
from bounds import FTS,HT,Q,bounds
NS='ShrincsGolfCandidate.CounterRank'
def generate():
    layout=bounds();txt='import ShrincsGolfCandidate.CounterRank.Tail\nnamespace '+NS+'\nset_option maxRecDepth 6144\nattribute [local irreducible] Upper PowerClaim\n'
    for name,p,B in [('fts',FTS,118000),('ht',HT,45500)]:
        n,d=p[1]-p[0],p[1]
        txt+=f'def {name}N : Nat := {n}\ndef {name}D : Nat := {d}\n'
        txt+=f'theorem {name}_half : 2*{name}N^{B} ≤ {name}D^{B} := by\n'
        pre=f'Upper {name}N {name}D {Q} ';x=(n*Q+d-1)//d
        txt+=f'  have h1 : {pre} 1 {x} := by unfold Upper; decide\n'
        data={1:x}
        def emit(i,j):
            m=i+j;u=(data[i]*data[j]+Q-1)//Q
            if m not in data:txts.append(f'  have h{m} : {pre} {m} {u} := @upper_add {name}N {name}D {Q} {i} {j} {data[i]} {data[j]} {u} (by decide) h{i} h{j} (by decide)\n');data[m]=u
            return m
        txts=[];bits=[int(t)for t in bin(B)[3:]];i=1
        for bit in bits:
            i=emit(i,i)
            if bit:i=emit(i,1)
        assert i==B and 2*data[i]<=Q
        txt+=''.join(txts)+f'  exact @half_of_upper {name}N {name}D {Q} {i} {data[i]} (by decide) h{i} (by decide)\n'
    for j,row in enumerate(layout['rows']):
        n='ht' if j else 'fts';k=row['whole_half_blocks'];M=row['trials'];b=row['one_half_block'];r=M-k*b
        txt+=f'theorem family{j}_tail : PowerClaim {n}N {n}D {k} {M} :=\n  @power_claim {n}N {n}D {b} {n}_half (by decide) {k} {r}\n'
    es=[v['family_failure_at_most_2_to_minus']for v in layout['rows']];m=192
    txt+='theorem sum_six_families : '+' + '.join(f'2^({m}-{s})'for s in es)+f' ≤ (2:Nat)^({m}-135) := by decide\n'
    txt+='end '+NS+'\n'
    return txt
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,required=True);a=p.parse_args();a.out.write_text(generate())
