import Family.XRaise
/-! A contraction for undoing the change of coordinates. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

open scoped NNReal
/-- Effective curvature is at least -(1-α)/(1+α). -/
def sector (α : ℝ) := -(1-α)/(1+α)

lemma sector_lt (C : Lag α) : sector α < 1 := by
  have := C.pos
  rw [sector,div_lt_one (by positivity)]
  linarith

lemma sector_ok (C : Lag α) (H : Valid p ℓ) (hg : Strong G (tilt α ℓ)) :
    Strong G (sector α) := by
  have h : sector α ≤ tilt α ℓ := by
    rw [sector,div_le_iff₀ (by linarith only [C.pos] : 0<1+α)]
    linarith only [C.strength H.hl (H.hl'.trans H.hp')]
  intro x y
  exact (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2))
      (sq_nonneg _))).trans (hg x y)

lemma forward_wall (hg : Strong G t) (ht : t < 1) (x y : E) :
    2*G.f y+‖(y-G.g y)-(x-G.g x)‖^2/(1-t) ≤
      2*G.f x+‖y-x‖^2+2*⟪G.g x,y-x⟫ := by
  have h := hg.major ht (upper_quad G x) y
  rw [show G.g y-(y-(x-G.g x))= -((y-G.g y)-(x-G.g x)) by abel,norm_neg,
    show y-(x-G.g x)=G.g x+(y-x) by abel,norm_add_sq_real] at h
  linarith only [h]

lemma forward_inner (hg : Strong G t) (ht : t < 1) (x y : E) :
    ‖(x-G.g x)-(y-G.g y)‖^2 ≤
      (1-t)*⟪(x-G.g x)-(y-G.g y),x-y⟫ := by
  have u := forward_wall hg ht x y
  have v := forward_wall hg ht y x
  rw [norm_sub_rev (y-G.g y),← neg_sub x y,norm_neg,inner_neg_right] at u
  rw [mul_comm,← div_le_iff₀ (sub_pos.mpr ht)]
  rw [show x-G.g x-(y-G.g y)=(x-y)-(G.g x-G.g y) by abel,
    inner_sub_left,real_inner_self_eq_norm_sq,inner_sub_left,
    show x-y-(G.g x-G.g y)=x-G.g x-(y-G.g y) by abel]
  linarith only [u,v]

lemma forward_lip (hg : Strong G t) (ht : t < 1) (x y : E) :
    ‖(x-G.g x)-(y-G.g y)‖ ≤ (1-t)*‖x-y‖ := by
  have hp := sub_pos.mpr ht
  have h := (forward_inner hg ht x y).trans
    (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hp.le)
  rcases (norm_nonneg (x-G.g x-(y-G.g y))).eq_or_lt with h0|h0
  · rw [← h0]; positivity
  rw [sq,mul_left_comm] at h
  exact le_of_mul_le_mul_left h h0

/-- Undo the inverse envelope by solving y+α/(1-α) ∇G(y)=x. -/
structure Center (G : Smooth E) (α : ℝ) where
  lag : Lag α
  lower : Strong G (sector α)
  P : E → E
  eqn : ∀ x, P x=(1-α) • x+α • (P x-G.g (P x))

theorem center_exists (C : Lag α) (H : Valid p ℓ) (hg : Strong G (tilt α ℓ)) :
    Nonempty (Center G α) := by
  have hl := sector_ok C H hg
  have hp := C.pos
  have h0 := sub_pos.mpr (sector_lt C)
  let k : ℝ≥0 := ⟨α*(1-sector α),by positivity⟩
  let T (x y : E) := (1-α) • x+α • (y-G.g y)
  have h (x : E) : ContractingWith k (T x) := by
    refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
    · change α*(1-sector α) < 1
      unfold sector
      field_simp
      linarith only [C.lt]
    intro u v
    unfold T
    rw [dist_add_left,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    change α*_ ≤ α*(1-sector α)*_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (forward_lip hl (sector_lt C) u v) hp.le
  exact ⟨C,hl,fun x => ContractingWith.fixedPoint (T x) (h x),
    fun x => (h x).fixedPoint_isFixedPt.symm⟩

end Relative
end PL01.Family
