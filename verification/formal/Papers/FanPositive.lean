import Papers.FanSlope
/-! Paper IV. A sum of squares gives nonnegativity without omitting the case ℓ = 0. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

namespace Motion
variable (M : Motion ℓ p K k)


set_option maxHeartbeats 700000 in
lemma gram (t d W : ℝ) :
    let x := M.angle t
    let c := 1+k^2*x^2
    c*(k^2*(d+x*W)^2+(ℓ*x*d+W)^2-(1-p)*(M.rad t)^2*d^2*k^2) =
      (c*W+x*(k^2+ℓ)*d)^2+p*k^2*(1-x^2)*(M.rad t)^2*d^2 := by
  intro x c
  have hd : (M.rad t)^2=1-ℓ*x^2 := (M.small t).sq
  rw [hd]
  unfold c
  linear_combination d^2*x^2*(ℓ*(1+k^2*x^2)-(k^2+ℓ))*M.eqn

lemma energy (hs : M.stationary P t) :
    let c := 1+k^2*M.angle t^2
    c*k^2*(2*p*M.line P t) =
      (c*M.W t+M.angle t*(k^2+ℓ)*M.disp P t)^2+
      p*k^2*(1-M.angle t^2)*(M.rad t)^2*M.disp P t^2 := by
  intro c
  have h1 : P 0+M.R t=M.disp P t+M.angle t*M.W t := by unfold disp X;ring
  have h2 : k*(ℓ*P 1+(1-p)*k*t)=ℓ*M.angle t*M.disp P t+M.W t := by
    unfold stationary at hs
    linear_combination ℓ*hs + M.coord t
  have h := M.slack hs
  rw [norm2,loss,mul_pow,sq_abs] at h
  change (P 0+M.R t)^2+(ℓ*P 1+(1-p)*k*t)^2-2*p*M.line P t=_ at h
  rw [h1] at h
  have he := M.gram t (M.disp P t) (M.W t)
  dsimp only at he
  rw [← h2] at he
  unfold c
  linear_combination he-(1+k^2*M.angle t^2)*k^2*h

lemma nonnegative (hs : M.stationary P t) : 0 ≤ M.line P t := by
  have hp := M.hp
  have hk := M.hk
  have hx := (M.small t).sq_lt
  apply nonneg_of_mul_nonneg_right _ (show 0<2*p by positivity)
  apply nonneg_of_mul_nonneg_right _ (show 0<(1+k^2*M.angle t^2)*k^2 by positivity)
  rw [M.energy hs]
  positivity

lemma positive (hs : M.stationary P t) (hw : M.W t≠0) : 0 < M.line P t := by
  have hp := M.hp
  have hk := M.hk
  have hx := (M.small t).sq_lt
  have hr := (M.small t).pos
  apply pos_of_mul_pos_right _ (show 0 ≤ 2*p by positivity)
  apply pos_of_mul_pos_right _ (show 0 ≤ (1+k^2*M.angle t^2)*k^2 by positivity)
  rw [M.energy hs]
  by_cases hd : M.disp P t=0
  · simp only [hd,mul_zero,add_zero,zero_pow (by decide : 2≠0)]
    positivity
  positivity

end Motion

end PL01.Family.PG.Fan
