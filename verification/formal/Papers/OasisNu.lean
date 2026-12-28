import Papers.OasisMoments
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}

def nu (x : ℝ) := (arctan x+x/(1+x^2))/2
def mu (x : ℝ) := (arctan x-x/(1+x^2))/2
def head (x : ℝ) := (1/(1+x^2)+realPhi 1 (x^2))/2
def tail (x : ℝ) := (1/(1+x^2)-realPhi 1 (x^2))/2

lemma attach (_hv : 0<v) (h : ℝ) :
    Pattern.reach v h^2*h=v*(v*h/(1+(v*h)^2)) := by
  rw [Pattern.reach,div_pow,Real.sq_sqrt (by positivity)]
  ring
/-- Paper III §6. The displayed ν has a plus sign. Its integral contribution is A−m₀. -/
theorem corrected_moment (hv : 0<v) (h k : ℝ) :
    m₀ v h k=Pattern.angle v h k-v*(nu (v*h)-nu (v*k)) := by
  rw [m₀,attach hv,attach hv,Pattern.angle,nu,nu]
  ring
theorem moment_discrepancy :
    (1:ℝ)*(nu (1*1)-nu (1*0))-m₀ 1 1 0=1/2 := by
  rw [corrected_moment one_pos]
  norm_num [Pattern.angle,nu]
  ring
theorem printed_moment_false : ¬∀ (v h k : ℝ),0<v → 0≤k → k≤h →
    m₀ v h k=v*(nu (v*h)-nu (v*k)) := by
  intro H
  have he := moment_discrepancy
  rw [H 1 1 0 one_pos le_rfl zero_le_one,sub_self] at he
  norm_num at he

lemma m0_mu (hv : 0<v) (h k : ℝ) :
    m₀ v h k=v*(mu (v*h)-mu (v*k)) := by
  rw [m₀,attach hv,attach hv,Pattern.angle,mu,mu]
  ring
lemma mu_tail (h : |x|<1) : mu x=x^3*tail x := by
  rw [mu,tail,arc_small h]
  field_simp
  ring
lemma nu_head (h : |x|<1) : nu x=x-x^3*head x := by
  rw [nu,head,arc_small h]
  field_simp
  ring
lemma mu_inv (hx : 0<x) (h : |x|<1) : mu x⁻¹=arctan 1-x+x^3*head x := by
  rw [show arctan 1-x+x^3*head x=arctan 1-(x-x^3*head x) by ring,← nu_head h,nu,mu,arctan_inv_of_pos hx,arctan_one]
  field_simp
  ring
lemma nu_inv (hx : 0<x) (h : |x|<1) : nu x⁻¹=arctan 1-x^3*tail x := by
  rw [← mu_tail h,nu,mu,arctan_inv_of_pos hx,arctan_one]
  field_simp
  ring

end PL01.Family.TwoQuery.Slate
