"""Export certified rate frontiers and bounds on the maxima over each family.
Outward-round probability endpoints in the catalogue; human logs are rounded."""
from k2_catalog import *
import math
def main():
    rec=pickle.loads((TMP/'front.pkl').read_bytes());arr=sorted(rec)
    groups=defaultdict(list);allrows=[]
    for idx,c in enumerate(arr,start=2):
        L0,H0,src=rec[c];lo=-bits(H0);hi=-bits(L0)
        v,h,b,s,g,k,D=costs(c)
        assert L0*g>ALLOW and b<=646493 and max(s,ceil((1804+h)*5024,4121))<=2799
        row=(idx,c.d,c.m,c.k,len(c.shapes),v,h,b,float(mom(b)),lo,hi,lo/v,hi/v,lo/h,hi/h)
        groups[c.d,c.m].append(row);allrows.append(row)
    names=('catalog_line','init_digit_bits','banks','root_bits','rounds','values','verify','build','moment_upper','I_low','I_high','I_per_value_low','I_per_value_high','I_per_compression_low','I_per_compression_high')
    def pareto(rows,path):
        out=[];best=-1
        for r in sorted(rows,key=lambda a:(a[11],a[13],a[9]),reverse=True):
            if r[13]<=best:continue
            out.append(r);best=r[13]
        with (W/path).open('w') as f:w=csv.writer(f);w.writerow(names);w.writerows(out)
    with (W/'k2-family-witnesses.csv').open('w') as f:
        w=csv.writer(f);w.writerow(names)
        for key,rows in sorted(groups.items()):w.writerow(max(rows,key=lambda r:r[9]))
    pareto(allrows,'k2-frontier.csv');pareto([a for a in allrows if a[9]>=100],'k2-frontier-100.csv')
    with (W/'k2-families.csv').open('w') as f:
        w=csv.writer(f);w.writerow(('family','cases','max_I_guarantee','max_I_ceiling','max_I_per_value_guarantee','max_I_per_value_ceiling','max_I_per_verifier_guarantee','max_I_per_verifier_ceiling','guarantee_witness_catalog_lines_I_iv_ic'))
        for key,a in [*sorted(groups.items()),('all',allrows)]:
            x=tuple(max(z[j] for z in a) for j in range(9,15))
            witnesses=tuple(max(a,key=lambda t:t[j])[0] for j in (9,11,13))
            w.writerow([str(key),len(a),*x,str(witnesses)])
            print(key,len(a),'maxima',*[round(v,6) for v in x],witnesses,flush=True)
    for desc,sel in [('all',allrows),('I_lb >=100',[a for a in allrows if a[9]>=100])]:
        for j in [9,11,13]:
            x=max(sel,key=lambda a:a[j]);print('witness',desc,names[j],x)
if __name__=='__main__':main()
