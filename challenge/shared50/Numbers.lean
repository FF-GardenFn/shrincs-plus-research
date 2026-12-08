import Init.Data.Rat.Lemmas
import Init.Omega

namespace ShrincsGolfCandidate.Shared50
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 3000

def msgPass : Rat := (14669742 : Rat)*(512*512*1024*416)*22483^2*5352^8/2^205
def varBound : Rat := 986103/1000000 * ((184530145793364 : Rat)/2^160)^2
def meanBound : Rat := 203981751913282/2^160
def excessMean : Rat := 9142949852369/2^160
def fee : Rat := 2/((132 : Rat)*2^121) + 1/2^178
def residual : Rat := 1/2^367+(1+2^31)/2^176+2^80*4*(varBound+meanBound^2)+1/2^160
def room : Rat := 2*((999568 : Rat)/(1000000*2^127)-residual-msgPass*excessMean)-fee-msgPass*meanBound

/-- Rational square certificate for the promoted max-form bound at the changed widths and gate. -/
theorem max_form_square :
    0≤room ∧ msgPass^2*varBound+(fee-msgPass*meanBound)^2≤room^2 ∧
    (999568 : Rat)/(1000000*2^127)<1/2^127 := by decide +kernel

def nodeC : Rat := 132*2^121
def nodeA : Rat := 132*2^120
def nodeS : Rat := 273*2^120
def pairD : Rat := nodeA^2
def tagCosts : List Rat := [2/nodeC, 1/2^128+1/nodeS, 1/nodeS+1/nodeC, 2/nodeC,
  1/pairD+1/nodeA, 1/pairD+1/nodeC, 1/pairD+1/2^128, 1/2^256+496/2^136, 1/2^128]

theorem biased_tag_rows : tagCosts.all (fun r => decide (r+1/2^182≤fee)) = true := by decide +kernel

theorem no_good_exponent : ((256+137 : Rat)*6931471808/10000000000)≤3/4*msgPass*2^25 := by decide +kernel

theorem size_exact : 2^1342 < 5623737805098915840*273^12*132^168 ∧
    5623737805098915840*273^12*132^168 ≤ 2^1343 ∧
    97+12*120+128*121+40*120+1343=2896*8 := by decide +kernel

theorem resource_arithmetic :
    442+2*512+400+401+4*6+37-3+50=2375 ∧ 4121*2896/5024=2375 ∧
    416*(11+22*42+6)+96*7+511=392639 ∧ 392639≤395263 := by decide +kernel

end ShrincsGolfCandidate.Shared50
