"""Adapt #117's actual lazy-to-eager shared-table proof, keeping its private tools definitional.
The only edit to the submitted copy of original Budgets is an appended bank of transparent
names for private lemmas; all upstream text remains an identical prefix. No trusted changes.
"""
import argparse,json,re,sys,tarfile
from pathlib import Path
from images import ROOT,HERE,AR,PIN,sha
sys.path.append(str(ROOT/'wct'));from source import get
W='ShrincsGolfCandidate.Wct5';N='ShrincsGolfCandidate.CounterRank'
ALIASES='tableSampler tableDraw Q_fts Q_ht mem_Q_fts mem_Q_ht ratio_fun_forall canonHtCurRoot_congr'.split()
def bridge():
    return '\nnamespace '+W+'.Budgets\nnamespace ForRank42\n'+''.join('noncomputable abbrev '+n+'42 := @'+W+'.Budgets.'+n+'\n' for n in ALIASES)+'end ForRank42\nend '+W+'.Budgets\n'
def source():
    assert sha(AR.read_bytes())==PIN
    with tarfile.open(AR)as t:raw=get(t,'Wct5/Budgets.lean').decode()
    text=raw[raw.index('theorem submission_completeness '):raw.index('/-! ### 8.')]
    p=text
    def sub(x,y,count=-1):
        nonlocal p
        assert x in p,x;p=p.replace(x,y,count)
    sub('theorem submission_completeness (href : OutputRefines) : submission.Completeness','theorem shared_all42 (machine : RankedOutputs) : submission42.Completeness')
    sub('submission.everyMessageSucceeds','submission42.everyMessageSucceeds')
    sub('evalWithAnswerFn_everyMessageSucceeds_of_good href','every_from_frames42 machine')
    sub('lt_trans (Finset.mem_range.mp hc1) (by unfold M_WOTS; norm_num)','lt_of_lt_of_le (Finset.mem_range.mp hc1) (cap_ranges idx.1.val).2.2')
    sub('lt_trans (Finset.mem_range.mp hc2) (by unfold M_WOTS; norm_num)','lt_of_lt_of_le (Finset.mem_range.mp hc2) (cap_ranges idx.1.val).2.2')
    sub('by unfold M_FTS; norm_num','by decide : ftsCap < 2^32')
    sub('M_FTS','ftsCap');sub('M_WOTS','(htCap idx.1.val)')
    sub('mem_Q_fts (Finset.mem_range.mp hc) _ _','mem_Q_fts (lt_of_lt_of_le (Finset.mem_range.mp hc) (cap_ranges 0).1) _ _')
    sub("mem_Q_fts hc' _ _","mem_Q_fts (lt_of_lt_of_le hc' (cap_ranges 0).1) _ _")
    sub('mem_Q_ht idx (Finset.mem_range.mp hc) _','mem_Q_ht idx (lt_of_lt_of_le (Finset.mem_range.mp hc) (cap_ranges idx.1.val).2.1) _')
    sub("mem_Q_ht idx hc' _","mem_Q_ht idx (lt_of_lt_of_le hc' (cap_ranges idx.1.val).2.1) _")
    sub('rw [hrEq, hhiVal','unfold nonce42\n          rw [hrEq, hhiVal');sub('rw [hrtEq, hhiVal','unfold frame42\n          rw [hrtEq, hhiVal')
    i=p.index('    have hsum2 :');j=p.index('  -- Step 4:',i);old=p[i:j]
    sig=old[:old.index(' := by')];left=sig[:sig.index(' ≤\n')]
    first=old[old.index('      have hterm :'):old.index('      rw [Finset.sum_const')]
    new=left+' =\n        ∑ l : Fin 5, (htRemPosBound l.val : ENNReal)*failMass decodeWots^(htCap l.val) := by\n'+first+'''      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    rw [hsum1,hsum2]
    calc
      _ ≤ (1:ENNReal)/2^132 + ∑ _l : Fin 5, (1:ENNReal)/2^132 :=
        add_le_add fts_mass42 (Finset.sum_le_sum fun l _ => ht_mass42 l)
      _ ≤ FAILURE := by
        rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
        first | norm_num [FAILURE] |
          have real : (1:ℝ)/2^132 + 5*(1/2^132) ≤ 1/2^128 := by norm_num
          have h := ENNReal.ofReal_le_ofReal real
          simpa only [FAILURE,ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_div_of_pos (by positivity),
            ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_one,ENNReal.ofReal_ofNat,
            Nat.cast_ofNat] using h
'''
    p=p[:i]+new+p[j:]
    for k in ALIASES:p=re.sub(r'\b'+k+r'\b','ForRank42.'+k+'42',p)
    assert 'evalWithAnswerFn_everyMessageSucceeds_of_good'not in p and 'fts_fail_bound'not in p and 'card_htPos_le'not in p and 'ht_fail_bound'not in p
    return 'import '+N+'.Success\nimport '+N+'.FamilyMass\nnamespace '+N+'.Table\nopen ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist '+W+' '+W+'.Wire '+W+'.Codebook '+W+'.Scheme '+W+'.Budgets '+N+'\nopen scoped BigOperators ENNReal\nset_option maxHeartbeats 950000\n'+p+'end '+N+'.Table\n'
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,required=True);a=ap.parse_args();a.out.write_text(source())
