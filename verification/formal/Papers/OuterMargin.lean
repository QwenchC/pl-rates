import Papers.Margin
/-! Uniform slack in the outer region and a strict line inequality there. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q : ℝ} 

structure Margin (F : Smooth E) (p : ℝ) (o : E) (c : ℝ) : Prop where
  zero : F.g o=0
  nn : ∀ y, 0 ≤ F.f y
  upper : ∀ y, F.f y ≤ ‖y-o‖^2/2
  pl : PL F p
  room : ∀ y, c*‖y-o‖^2 ≤ relief F p o y

lemma far_gain (hp : p ∈ Ioo (0:ℝ) 1) (he : ‖F.g y-(y-o)‖ ≤ (1-p)/4*‖y-o‖)
    (hf : F.f y ≤ ‖y-o‖^2/2) :
    ‖y-o‖^2/4 ≤ ‖F.g y‖^2 ∧ 2*p*F.f y ≤ ‖F.g y‖^2 ∧
    (1-p)/2*‖y-o‖^2 ≤ relief F p o y := by
  have h1 := norm_le_norm_sub_add (y-o) (F.g y)
  rw [norm_sub_rev (y-o) (F.g y)] at h1
  have ht := (show 0 < 1-p from sub_pos.mpr hp.2)
  have ha : (1-(1-p)/4)*‖y-o‖ ≤ ‖F.g y‖ := by linarith only [h1,he]
  have hp' := hp.1
  have h2 := pow_le_pow_left₀
    (mul_nonneg (show 0 ≤ 1-(1-p)/4 by linarith) (norm_nonneg _)) ha 2
  rw [mul_pow] at h2
  refine ⟨?_,?_,le_trans ?_ (le_max_right _ _)⟩
  · linarith only [h2,mul_le_mul_of_nonneg_right (show 1/4 ≤ (1-(1-p)/4)^2 by nlinarith)
      (sq_nonneg ‖y-o‖)]
  · linarith only [mul_le_mul_of_nonneg_left hf hp'.le,h2,
      mul_le_mul_of_nonneg_right (show p ≤ (1-(1-p)/4)^2 by nlinarith [sq_nonneg (1-p)])
        (sq_nonneg ‖y-o‖)]
  unfold room
  have hh := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (show ((1-p)/4)^2 ≤ (1-p)/2 by nlinarith)
    (sq_nonneg ‖y-o‖)]

structure Pad (F : Smooth E) (o x : E) (p ℓ H Q c : ℝ) (Y : E) (θ : ℝ) extends Margin F p o c where
  low : Strong F ℓ
  hp : p ∈ Ioo (0:ℝ) 1
  hH : 0 < H
  hQ : Q ∈ Ioo (0:ℝ) 1
  hx : 0 < F.f x
  nonzero : Y ≠ 0
  error : ‖Y-F.g x‖≤θ*‖F.g x‖
  eqn : F.f (probe Y H x) = Q*F.f x
  strict : ∀ t : ℝ, t ≠ H → Q*F.f x < F.f (probe Y t x)
  close : 2*F.f x < (1-c)*‖x-o‖^2
  clear : ∀ t : ℝ, 2*(Q*F.f x) < (1-c)*‖probe Y t x-o‖^2

end PL01.Family.Ties
