"""Specialize the accepted H42 blind-game proof to its exact occupancy margin.
These are normal Lean proof sources for the full project, not a local full-library compile.
"""
from prove_window import U,decl
O=U+'.Security.WctOccupancy';B=U+'.Security.BlindBound'
def replace_one(s,a,b):
    assert s.count(a)==1,(a,s.count(a));return s.replace(a,b)
def occupancy(s):
    a=decl(s,'wct_occupancy_rat_le').replace('wct_occupancy_rat_le','window_occupancy_rat_le').replace('≤ 1 / 2 ^ 129 := by','≤ 4 / (5 * 2 ^ 129) := by')
    p=a.index('  have h4 :');q=a.index('  have hmul',p)
    a=a[:p]+'''  have sharpN : 5 * scaledQuarterSum 0 wctPoly5 ≤ 4 * (3 * 2 ^ 26) ^ 5 := by decide
  have sharpQ : (5 : ℚ) * (scaledQuarterSum 0 wctPoly5 : ℚ) ≤
      4 * (3 * 2 ^ 26 : ℚ) ^ 5 := by exact_mod_cast sharpN
  have h4 : (scaledQuarterSum 0 wctPoly5 : ℚ) ≤ (4/5 : ℚ) * (3 * 2 ^ 26 : ℚ) ^ 5 := by linarith
  have hbound : average (1 / 2 ^ 42) n (fun r => evalFallingIdx r 0 wctPoly5) ≤
      ((4/5 : ℚ) * (3 * 2 ^ 26 : ℚ) ^ 5) / 4 ^ 15 := by
    calc average (1 / 2 ^ 42) n (fun r => evalFallingIdx r 0 wctPoly5)
        ≤ evalPowIdx (1 / 4) 0 wctPoly5 := h1.trans h2
      _ = (scaledQuarterSum 0 wctPoly5 : ℚ) / 4 ^ 15 := h3
      _ ≤ ((4/5 : ℚ) * (3 * 2 ^ 26 : ℚ) ^ 5) / 4 ^ 15 := div_le_div_of_nonneg_right h4 (by positivity)
'''+a[q:]
    a=replace_one(a,'(((3 * 2 ^ 26 : ℚ) ^ 5) / 4 ^ 15) := hmul','(((4/5 : ℚ) * (3 * 2 ^ 26 : ℚ) ^ 5) / 4 ^ 15) := hmul')
    a=replace_one(a,'_ = 1 / 2 ^ 129 := by','_ = 4 / (5 * 2 ^ 129) := by')
    b=decl(s,'expected_coverageDensity_le').replace('expected_coverageDensity_le','window_expected_coverage_le').replace('≤ (1 : ENNReal) / 2 ^ 129','≤ (4 : ENNReal) / (5 * 2 ^ 129)')
    b=b[:b.index('    _ ≤ ratToENNReal (1 / 2 ^ 129)')]+'''    _ ≤ ratToENNReal (4 / (5 * 2 ^ 129)) := ratToENNReal_mono (window_occupancy_rat_le n hn)
    _ = (4 : ENNReal) / (5 * 2 ^ 129) := by
        rw [show (4 / (5 * 2 ^ 129) : ℚ) = ((4 : Nat) : ℚ) / ((5 * 2 ^ 129 : Nat) : ℚ) by push_cast; norm_num,
            ratToENNReal_div_nat _ _ (by positivity)]
        push_cast <;> norm_num
'''
    return replace_one(s,'end '+O,'\n'+a+'\n'+b+'\nend '+O)
def blind(s):
    factor='((3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ + (4 : ENNReal) / (5 * 2 ^ 129))'
    a=decl(s,'blind_bound');a=a[:a.index('    _ = (Q : ENNReal) * ((4 : ENNReal)')]
    a=a.replace('theorem blind_bound','theorem window_blind_bound').replace('(Q : ENNReal) / 2 ^ SECURITY_BITS := by','(Q : ENNReal) * '+factor+' := by').replace('(1 : ENNReal) / 2 ^ 129','(4 : ENNReal) / (5 * 2 ^ 129)').replace('WctOccupancy.expected_coverageDensity_le','WctOccupancy.window_expected_coverage_le')
    b='theorem window_legacy_secure (adv : Adversary wct5Sizes) (Q : Nat) :\n    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤\n      (Q : ENNReal) * '+factor+' := by\n  exact (real_le_trimmed adv Q).trans\n    ((trimmed_le_detached_shared adv Q).trans\n      ((detached_le_blind adv Q).trans (window_blind_bound adv Q)))\n'
    return replace_one(s,'end '+B,'\n'+a+'\n'+b+'\nend '+B)

