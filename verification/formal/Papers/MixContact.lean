import Papers.ConeEnd
import Papers.Identify
import Papers.TiltAngle
/-! The quadratic comparison is strictly improving on positive PL contacts. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}

lemma angular_room (hc : (1-a)/2 < c) {w : ℝ} (hw : 0 < w)
    (hs : a*‖y‖ ≤ w) (hi : c*w*‖y‖ ≤ ⟪x,y⟫) (hx : ‖x‖=w) (ha : 0 < a) :
    ‖x-(x+y)‖^2 < (1-a/(1+a))*‖x+y‖^2 := by
  rw [show x-(x+y) = -y by abel,norm_neg,norm_add_sq_real,hx]
  rw [show 1-a/(1+a) = 1/(1+a) by field_simp;ring,one_div,← div_eq_inv_mul,
    lt_div_iff₀ (by positivity)]
  rcases eq_or_ne y 0 with h|h
  · simp [h,sq_pos_of_pos hw]
  have hh := mul_lt_mul_of_pos_right hc (mul_pos hw (norm_pos_iff.mpr h))
  linarith only [hh,hi,mul_le_mul_of_nonneg_right hs (norm_nonneg y),
    mul_le_mul_of_nonneg_right hs hw.le]

variable [CompleteSpace E] [FiniteDimensional ℝ E]

lemma improve (C : Pattern κ d r) (A : Axes E) (hm : 0 < κ.m)
    (ht : (1-κ.a)/2 < cos C.turn)
    (hx : 0 < (C.finite A 1).f x)
    (he : ‖(C.finite A 1).g x‖^2 ≤ 2*κ.p*(C.finite A 1).f x) :
    ‖(C.finite A 1).g x - (x-(C.cutTail A 1).endPt)‖^2 <
      (1-κ.p)*‖x-(C.cutTail A 1).endPt‖^2 := by
  let D := C.cutTail A 1
  let M := D.trace.lift
  let u := M.pt x
  let g := M.grad x
  have ha := κ.ha
  have hp : 0 < ‖g‖^2 :=
    (mul_pos (mul_pos (by norm_num) κ.pl_pos) hx).trans_le (D.trace.objective_pl x)
  have h1 : ‖g‖^2 ≤ 2*κ.a*energy κ.m u := by
    change ‖g‖^2 ≤ 2*(κ.a/(1+κ.a))*(energy κ.m u+‖g‖^2/2) at he
    field_simp at he
    linarith only [he]
  obtain ⟨k,hk,T,hT,hn,hu,hg⟩ := identify D hm (M.mem x) (M.support x) h1
  change u.1 = k.1 at hu
  change g = -(k.2 • T) at hg
  have h0 := D.nonneg hk
  have hnorm : ‖g‖=k.2 := by
    rw [hg,norm_neg,norm_smul,Real.norm_eq_abs,hn,abs_of_nonneg h0,mul_one]
  have hw : 0 < k.2 := by nlinarith
  have hs := (D.chord hT hk D.end_mem h0).1
  simp only [sub_zero] at hs
  rw [norm_sub_rev] at hs
  have hi : cos C.turn*k.2*‖k.1-D.endPt‖ ≤ ⟪g,k.1-D.endPt⟫ := by
    rw [hg,inner_neg_left,real_inner_smul_left,norm_sub_rev,
      show k.1-D.endPt = -(D.endPt-k.1) by abel,inner_neg_right]
    linarith only [mul_le_mul_of_nonneg_left (secant C A hk hT) h0]
  have hv : x-D.endPt = g+(k.1-D.endPt) := by rw [← hu];change _=x-u.1+_;abel
  change ‖g-(x-D.endPt)‖^2 < (1-κ.p)*‖x-D.endPt‖^2
  rw [hv]
  exact angular_room ht hw hs hi hnorm ha

end PL01.Family.Ties
