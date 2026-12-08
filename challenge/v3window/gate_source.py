"""Generate the four straight-line RV64IM comparisons and their exact post-HASH paths."""
from machine_check import N,pc,module

ADDRESSES=(8736,8752,8760)
BOUNDS=(152000,384,7640**4,7640**3*3150)
BRANCHES=(1387,1390,1394,1398)
PRES=('threshold','leaf','codeA','codeB')
G=N+'.FtsGate'
def st(i):
    return 's' if i==1384 else '(fg'+str(i)+' s)'

def units():
    # The comparisons below are hypotheses about the literal image, checked by the
    # fetch lemmas. Do not infer any instruction from a trace or its annotation.
    instr={
      1384:'.LD .x6 .x12 0#12',1385:'.SLLI .x7 .x6 32#6',1386:'.SRLI .x7 .x7 32#6',
      1388:'.SRLI .x7 .x6 32#6',1389:'.ANDI .x7 .x7 511#12',1391:'.LD .x7 .x12 16#12',
      1392:'.SLLI .x7 .x7 12#6',1393:'.SRLI .x7 .x7 12#6',1395:'.LD .x7 .x12 24#12',
      1396:'.SLLI .x7 .x7 13#6',1397:'.SRLI .x7 .x7 13#6',1399:'.JAL .x0 28#21'}
    for j,i in enumerate(BRANCHES):instr[i]=f'.BGEU .x7 .x{16+j} {4*(1400-i)}#13'
    mask0='(s.getMem 8736#64)';mask2='(s.getMem 8752#64)';mask3='(s.getMem 8760#64)'
    fields=[f'(({mask0} <<< (32 : Nat)) >>> (32 : Nat))',f'(({mask0} >>> (32 : Nat)) &&& 511#64)',
            f'(({mask2} <<< (12 : Nat)) >>> (12 : Nat))',f'(({mask3} <<< (13 : Nat)) >>> (13 : Nat))']
    wr={1384:(6,mask0),1385:(7,mask0+' <<< (32 : Nat)'),1386:(7,fields[0]),
        1388:(7,mask0+' >>> (32 : Nat)'),1389:(7,fields[1]),1391:(7,mask2),
        1392:(7,mask2+' <<< (12 : Nat)'),1393:(7,fields[2]),1395:(7,mask3),
        1396:(7,mask3+' <<< (13 : Nat)'),1397:(7,fields[3])}
    inds=(range(1384,1388),range(1388,1391),range(1391,1395),range(1395,1400))
    out={}
    states=''
    for i in range(1384,1400):
        t=st(i)
        if i in wr:
            r,value=wr[i];t=f'({t}.setReg .x{r} ({value}))'
        dst=1406 if i==1399 else i+1
        states+=f'def fg{i+1} (s : MachineState) := {t}.setPC {pc(dst)}\n'
    out[G+'States']=module([G+'Base'],states)
    for j,indices in enumerate(inds):
        fetch='';ops=''
        for i in indices:
            op=instr[i];t=st(i)
            fetch+=f'theorem fgFetch{i} (s : MachineState) (pos : s.pc={pc(i)}) : fetch verify s=some (.base ({op})) := by unfold fetch; rw [pos]; rfl\n'
            l=op.startswith('.LD');pos=f' (pos : s.pc={pc(i)})' if i==1384 else ''
            if i in BRANCHES:
                off=4*(1400-i);reg=16+j
                numeric=(f'lowWordBits {mask0} 32 32 (by decide)',f'ftsIndexBits {mask0}',f'lowWordBits {mask2} 12 52 (by decide)',f'lowWordBits {mask3} 13 51 (by decide)')[j]
                ops+=f'theorem fgField{j} (s : MachineState) : ({t}.getReg .x7).toNat=fField{j} s := {numeric}\n'
                for yes in (True,False):
                    d='LT' if yes else 'GE';cond='' if yes else '¬'
                    targ=f'(fg{i+1} s)' if yes else f'({t}.setPC {pc(1400)})'
                    ops+=f'theorem fgStep{i}{d} (s : MachineState) (cfg : FtsConstants s) (h : {cond}fField{j} s<{BOUNDS[j]}) : ordinaryStep {t} (.base ({op}))=some {targ} := by\n'
                    ops+=f'  have bound : ({t}.getReg .x{reg}).toNat={BOUNDS[j]} := by change (s.getReg .x{reg}).toNat=_; rw [cfg.{PRES[j]}]; rfl\n'
                    ops+=f'  exact gateBranch{d} {t} .x{reg} {off}#13 (by rw [fgField{j},bound]; exact h)\n'
            else:
                ops+=f'theorem fgStep{i} (s : MachineState){pos}'+(' (cfg : FtsConstants s)' if l else '')+f' : ordinaryStep {t} (.base ({op}))=some (fg{i+1} s) := by\n'
                if l:
                    offset=(0 if i==1384 else 16 if i==1391 else 24);rd=6 if i==1384 else 7
                    ops+=f'  have addr : {t}.getReg .x12+signExtend12 {offset}#12={8736+offset}#64 := by change s.getReg .x12+signExtend12 {offset}#12=_; rw [cfg.response]; decide\n'
                    ops+=f'  apply (gateRead {t} .x{rd} {offset}#12 {8736+offset}#64 addr (by decide)).trans\n'
                    ops+=('  unfold fg1385; rw [pos]; rfl\n' if i==1384 else '  rfl\n')
                else:ops+='  rfl\n'
        out[G+'Fetch'+str(j)]=module([N+'.Verify'],fetch)
        out[G+'Ops'+str(j)]=module([G+'States'],ops)
    for k,last in enumerate((*BRANCHES,1399)):
        final=f'({st(last)}.setPC {pc(1400)})' if k<4 else '(fg1400 s)'
        n=last-1384+1
        pre=' '.join(f'(h{z} : '+('¬' if k==z else '')+f'fField{z} s<{BOUNDS[z]})' for z in range(min(k+1,4)))
        name=f'fgPath{k}'
        s=f'theorem {name} (s : MachineState) (pos : s.pc={pc(1384)}) (cfg : FtsConstants s) {pre} : Steps verify s {n} {n} {final} := by\n'
        for i in range(1384,last+1):
            params=' pos cfg' if i==1384 else (' cfg' if i in (1391,1395) else '')
            if i in BRANCHES:
                b=BRANCHES.index(i);step=f'fgStep{i}'+('GE' if b==k else 'LT')+f' s cfg h{b}'
            else:step=f'fgStep{i} s'+params
            s+=f'  refine Steps.step (fgFetch{i} {st(i)} '+('pos' if i==1384 else 'rfl')+f') ({step}) (k := {last-i}) (c := {last-i}) ?_\n'
        s+='  exact Steps.refl _\n'
        out[G+'Path'+str(k)]=module([u+str(j) for j in range(min(k+1,4)) for u in (G+'Fetch',G+'Ops')],s)
    return out
