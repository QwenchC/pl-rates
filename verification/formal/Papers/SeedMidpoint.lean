import Papers.SeedRetain
import Papers.SeedSizes
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Seeds
open Oracle
variable {q : Plan} {F : Smooth E} {A B P H C U V X : E}

omit [CompleteSpace E] in
lemma third (g : Good q) (h : 2*q.width ≤ 1.708*q.t) {e : ℝ}
    (hg : 2*(1-q.a) ≤ q.γ) (he : 0 ≤ e) (B : E)
    (hm : q.width*⟪A,P+H⟫+⟪P+H,H⟫ ≤ e) :
    target q A P ≤ (three q).keep q A B P H e := by
  have hz : (1-q.a)/2*‖P+(2:ℝ) • H‖^2 ≤ (three q).keep q A B P H e := by
    rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
      real_inner_smul_right]
    simp only [Core.keep,three]
    rw [inner_add_right,inner_add_left,real_inner_self_eq_norm_sq] at hm
    linarith only [mul_le_mul_of_nonneg_left hm g.lo,mul_le_mul_of_nonneg_right hg he]
  rcases le_total (max (‖P‖-1.708*q.t*‖A‖) 0) ‖P+(2:ℝ) • H‖ with hr|hr
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) hr 2)
      (div_nonneg g.lo (by norm_num : (0:ℝ)≤2))).trans hz
  rcases le_total ‖P‖ (1.708*q.t*‖A‖) with hx|hx
  · rw [target,max_eq_right (sub_nonpos.mpr hx),sq,zero_mul,mul_zero]
    exact (mul_nonneg (by linarith only [g.lo]) (sq_nonneg _)).trans hz
  rw [max_eq_left (sub_nonneg.mpr hx)] at hr
  have hy : 2*‖P+H‖ ≤ ‖P‖+(‖P‖-2*q.width*‖A‖) := by
    have h₀ := norm_add_le P (P+(2:ℝ) • H)
    rw [show P+(P+(2:ℝ) • H)=(2:ℝ) • (P+H) by module,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h₀
    linarith only [h₀,hr,mul_le_mul_of_nonneg_right h (norm_nonneg A)]
  have hj : ⟪A,P+H⟫ ≤ ‖A‖*(‖P‖-q.width*‖A‖) := by
    apply (real_inner_le_norm _ _).trans
    exact mul_le_mul_of_nonneg_left (by linarith only [hy]) (norm_nonneg _)
  rw [inner_add_right] at hj
  rw [target,max_eq_left (sub_nonneg.mpr hx)]
  apply le_trans (b:=(1-q.a)/2*(‖P‖-2*q.width*‖A‖)^2)
  · apply mul_le_mul_of_nonneg_left _ (by linarith only [g.lo])
    exact pow_le_pow_left₀ (sub_nonneg.mpr hx)
      (by linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg A)]) _
  simp only [Core.keep,three]
  linarith only [mul_le_mul_of_nonneg_left hj (mul_nonneg g.lo g.width),
    mul_nonneg (show 0 ≤ q.γ by linarith only [g.lo,hg]) he]

def Retention (q : Plan) (c : Core) : Prop :=
  (c=two q ∧ 0 ≤ q.γ) ∨ (c=three q ∧ 2*(1-q.a) ≤ q.γ ∧ 2*q.width ≤ 1.708*q.t)

namespace Run
variable (r : Run q F A B P H U V X)
include r

lemma retained (g : Good q) (m : Model q.D F) {c : Core} (hc : Retention q c) :
    target q A P ≤ c.keep q A B P H (extra q F A) := by
  have he : 0 ≤ extra q F A := m.fees g.hp _ _
  rcases hc with ⟨rfl,h⟩|⟨rfl,h,i⟩
  · exact pair g (r.long g m) h he P H
  · exact third g i h he _ (r.midpoint g m)
end Run

end Coin.Seeds
end PL01.Family
