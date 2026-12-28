import Family.WBest
/-! Certified enclosure of the optimal step and value from one nearby contact. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
/-- Data of a contact obtained at any relative error t. -/
structure Contact (p ℓ h t r C η : ℝ) : Prop where
  step : 0 ≤ h
  error : 0 ≤ t
  cost : factorSq p ℓ h t=r^2
  supports : Floor p ℓ h (h*t) r C η

namespace Contact
def normSq (e C : ℝ) := 1+e^2-2*e*C
def lin (p e r C d : ℝ) := (e-C)*(r+p*d)
def low (p e r C η d : ℝ) := r^2+2*η*r*d+p*η*d^2-η*lin p e r C d^2/(p*normSq e C)
def center (p e r C d : ℝ) := lin p e r C d/(p*normSq e C)

lemma complete_square (hp : 0<p) (hd : 0<normSq e C) :
    minor p r C η a (e*a+d) =
      low p e r C η d+p*η*normSq e C*(a+center p e r C d)^2 := by
  unfold minor low center
  field_simp
  unfold lin normSq
  ring

variable (J : Contact p ℓ h t r C η)
include J

lemma transfer (H : Valid p ℓ) (he : 0≤e) (k : ℝ) :
    |amplitude p ℓ k e-r| ≤ travel k e h t := by
  have hx : amplitude p ℓ h t=r := by rw [amplitude,J.cost,sqrt_sq J.supports.r0]
  rw [← hx]
  exact amplitude_lip H he J.error

lemma norm_pos (he : 0≤e) (he' : e<1) : 0<normSq e C := by
  unfold normSq
  linarith only [sq_pos_of_pos (sub_pos.mpr he'),mul_le_of_le_one_right he J.supports.co.2]

lemma lower_bound (H : Valid p ℓ) (he : 0≤e) (he' : e<1) (hk : 0≤k) :
    let d := h*e-h*t
    low p e r C η d+p*η*normSq e C*(k-h+center p e r C d)^2 ≤ factorSq p ℓ k e := by
  intro d
  have hu := J.supports.lower k e hk he
  rw [← complete_square H.hp (J.norm_pos he he'),show e*(k-h)+d=k*e-h*t by unfold d;ring]
  exact hu

lemma upper_bound (H : Valid p ℓ) (he : 0≤e) :
    factorSq p ℓ h e ≤ (r+|h*e-h*t|)^2 := by
  have hx := (abs_le.mp (J.transfer H he h)).2
  rw [travel,sub_self,abs_zero,zero_add,abs_of_nonneg J.step] at hx
  rw [← sq_amplitude H he h]
  exact pow_le_pow_left₀ (amplitude_nn ..) (by linarith only [hx]) 2

/-- The test point h and its error t need not coincide with the true minimizer k
    or the desired error e. The right hand side uses only test data. -/
theorem enclose (H : Valid p ℓ) (he : 0≤e) (he' : e<1) (B : Best p ℓ e k) :
    let d := h*e-h*t
    let L := low p e r C η d
    let U := (r+|d|)^2
    max 0 L ≤ factorSq p ℓ k e ∧ factorSq p ℓ k e ≤ U ∧
    |k-(h-center p e r C d)| ≤ √((U-L)/(p*η*normSq e C)) := by
  intro d L U
  have h0 := H.hp.trans_le J.supports.eta.1
  have hm := mul_pos (mul_pos H.hp h0) (J.norm_pos he he')
  have hv : L+p*η*normSq e C*(k-h+center p e r C d)^2 ≤ factorSq p ℓ k e :=
    J.lower_bound H he he' B.1.le
  have hu : factorSq p ℓ k e ≤ U := (B.2 h).trans (J.upper_bound H he)
  refine ⟨max_le (factor_nonneg H he _) (le_trans (le_add_of_nonneg_right
    (mul_nonneg hm.le (sq_nonneg _))) hv),hu,?_⟩
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,show k-(h-center p e r C d)=k-h+center p e r C d by ring,le_div_iff₀ hm]
  linarith only [hv,hu]

end Contact
end Relative
end PL01.Family
