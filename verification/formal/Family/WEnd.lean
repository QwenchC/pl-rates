import Family.WBall
/-! Endpoint classes, high steps and errors at or above one. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
lemma benchmark_lower (H : Valid p ℓ) (he : 0≤e) (h : ℝ) :
    (bench p h e)^2 ≤ factorSq p ℓ h e := by
  obtain ⟨G,v,hp,hl,hn,_,hv,hr,ht⟩ := line_sharp H h he
  have hx := (sharp H he h).1 G hp hl hn _ _ ((step_iff G.g he).mpr (hr 0))
  rw [ht (0+1),pow_one] at hx
  exact le_of_mul_le_mul_right hx hv

lemma sc_positive (hp : 0<p) (he : 0≤e) (he' : e<1) : 0<scStep p e := by
  have ht := mul_pos hp (sub_pos.mpr he')
  unfold scStep
  positivity

theorem edge_best (H : Valid p ℓ) (hi : ¬Interior p ℓ) (he : 0≤e) (he' : e<1) :
    Best p ℓ e (scStep p e) := by
  have hx := sc_positive H.hp he he'
  refine ⟨hx,fun k => ?_⟩
  rcases eq_or_ne k (scStep p e) with h0|h0
  · rw [h0]
  rw [strong_all H hi hx.le he he'.le]
  exact (bench_optimal H he he' h0).le.trans (benchmark_lower H he _)

theorem uncontrolled_best (H : Valid p ℓ) (he : 1≤e) (h : ℝ) :
    1 ≤ factorSq p ℓ h e ∧
      (factorSq p ℓ h e=1 ↔ h=0 ∨ (e=1 ∧ 0≤h ∧ h≤1)) := by
  rw [uncontrolled H he]
  have hx : 1≤amp h e := le_of_not_gt fun hu =>
    he.not_gt ((stable_iff (zero_le_one.trans he)).mp hu).2.2
  refine ⟨by nlinarith only [hx],?_⟩
  have heq : amp h e ^ 2=1 ↔ amp h e=1 :=
    ⟨fun h1 => by nlinarith only [hx,h1],fun h1 => by rw [h1,one_pow]⟩
  rw [heq,amp]
  constructor
  · intro hu
    have h0 : 0≤h := by
      linarith only [hu,le_abs_self (1-h),mul_nonneg (abs_nonneg h) (zero_le_one.trans he)]
    rw [abs_of_nonneg h0] at hu
    rcases h0.eq_or_lt with hz|hz
    · exact .inl hz.symm
    have ht : e≤1 := le_of_mul_le_mul_left
      (by linarith only [hu,le_abs_self (1-h)] : h*e≤h*1) hz
    have hv := le_antisymm ht he
    rw [hv,mul_one] at hu
    exact .inr ⟨hv,h0,by linarith only [hu,neg_le_abs (1-h)]⟩
  rintro (rfl|⟨rfl,h0,h1⟩)
  · norm_num
  rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg h0,mul_one,sub_add_cancel]

theorem high_value (H : Interior p ℓ) (hh : 1<h) (he : 0≤e)
    (ht : 1≤test (param H) h e) : factorSq p ℓ h e=(right h e)^2 := by
  let r := right h e
  let a := h*e/r
  have hr : 0<r := right_pos hh he
  have ha : Shift a :=
    ⟨div_nonneg (mul_nonneg (zero_lt_one.trans hh).le he) hr.le,
     (div_lt_one hr).mpr (by unfold r right;linarith only [hh])⟩
  have hd : a*r=h*e := div_mul_cancel₀ _ hr.ne'
  have hx : adjusted a h-1=r := by
    apply mul_left_cancel₀ ha.gap.ne'
    rw [ha.right_sub,sub_mul,hd]
    unfold r right
    ring
  let K := ha.inside H
  have hi : boundary (param K) ≤ r := by
    apply ((poly_mono (param K)).le_iff_le (boundary_pos _).le hr.le).mp
    rw [boundary_eq,ha.boundary_price H hx]
    exact ht
  have hg : price p ℓ h a=r^2 := by
    rw [price,rate_interior K (zero_lt_one.trans (ha.hgt hh)),factor_high _ (hi.trans hx.ge),hx]
  have hb : weighted p ℓ h a=(h*e)^2 := by rw [weighted,hg,← mul_pow,hd]
  exact (ha.solves H.valid he hb).trans hg

end Relative
end PL01.Family
