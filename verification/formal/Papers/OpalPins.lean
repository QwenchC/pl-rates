import Papers.OpalSign
import Papers.CedarD057
import Papers.CedarG104
import Papers.CedarB057
import Papers.CedarA036
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

def thirdL : Pin := ⟨110895678631648,10^15⟩
def thirdR : Pin := ⟨110895678631651,10^15⟩
theorem thirdSigns :
    thirdL.pos Delta.patch057 (Delta.obs 20)=true ∧
    thirdR.neg Delta.patch057 (Delta.obs 20)=true := by decide +kernel
def secondL : Pin := ⟨225537633112210,10^15⟩
def secondR : Pin := ⟨225537633112213,10^15⟩
theorem secondSigns :
    secondL.pos Gamma.patch104 (Gamma.obs 16)=true ∧
    secondR.neg Gamma.patch104 (Gamma.obs 16)=true := by decide +kernel
def firstL : Pin := ⟨389907433324296,10^15⟩
def firstR : Pin := ⟨389907433324300,10^15⟩
theorem firstSigns :
    firstL.pos Beta.patch057 (Beta.obs 16)=true ∧
    firstR.neg Beta.patch057 (Beta.obs 16)=true := by decide +kernel
def stepL : Pin := ⟨488580757945062,10^15⟩
def stepR : Pin := ⟨488580757945065,10^15⟩
theorem stepSigns :
    stepL.neg Alpha.patch036 (Alpha.obs 18)=true ∧
    stepR.pos Alpha.patch036 (Alpha.obs 18)=true := by decide +kernel

end PL01.Family.TwoQuery.Slate
