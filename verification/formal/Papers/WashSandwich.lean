import Papers.WashRecipes
import Papers.WashLarge
import Papers.TrailArcSharp
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ω R ν p r b : ℝ} {F : Smooth E} {f : Arena E q ε ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

open Seeds Coin.Finite
variable {η : ℝ}

lemma three_bound (h : Band p η) : atoms p 3 ≤ (actual η).value :=
  at_most fun _ => three_ok h.usable h.rep

lemma two_bound (h : Band p η) : atoms p 2 ≤ benchmark a₀ η (bi a₀ K₂ η).top := by
  have w := bi_accepted a_pos.le a_sq k₂pos.le k₂cube h.pos h.small
  exact (at_most fun _ => two_ok w h.rep
    (by simp [Plan.β,Recipe.plan,bi])).trans_eq (w.safe.value w.good)

theorem full_lower (h : Band p (eta p)) : floor₃ p-128*p^2 ≤ full p := by
  obtain ⟨ω,w⟩ := policy_exists h
  obtain ⟨d,hd⟩ := universal w h.rep
  have hb := bill h
  have hε := w.ep
  rw [rad,sq_sqrt hε.le] at hb
  have hc : (eta p)^3 ≤ 2*p := by
    have ht := (eq_div_iff (show 1+(eta p)^3≠0 by positivity)).mp h.rep
    nlinarith only [ht,mul_le_mul_of_nonneg_left (show (eta p)^3 ≤ 1 by
      linarith only [w.es]) h.hp.le]
  apply le_trans _ (full_dim p d)
  apply le_csInf ⟨1,entry p d⟩
  intro r hr
  unfold floor₃ curve
  rw [←hb]
  linarith only [hd r hr,pow_le_pow_left₀ hε.le hc 2]

theorem sandwich (h : Band p (eta p)) :
    floor₃ p-128*p^2 ≤ full p ∧ full p ≤ atoms p 3 ∧ atoms p 3 ≤ ceil₃ p :=
  ⟨full_lower h,unrestricted p (by decide),(three_bound h).trans_eq h.computed⟩

lemma margin : Accurate (fun p => floor₃ p-128*p^2) C₃ := by
  have he := (Asymptotics.isBigO_refl (fun p : ℝ => p^2)
    (𝓝[>] (0:ℝ))).const_mul_left (128:ℝ)
  have hl := lower_curve
  unfold Accurate at *
  simpa only [sub_right_comm (floor₃ _) (series _ _)] using hl.sub he

end PL01.Family.Coin.Trails.Arc.Shield
