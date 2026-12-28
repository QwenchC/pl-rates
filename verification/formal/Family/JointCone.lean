import Family.Sector
/-! A five-inequality certificate using the gradient at an intermediate point. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Sector
variable {a β ℓ : ℝ}
def core (a : ℝ) (u v j : E) :=
  2*a*(1-a)*(1+a)*‖u‖^2+(1-a)^2*(1+a)*‖v‖^2+2*a^2*(1+a)*‖j‖^2+
    4*a^2*(1-a)*(⟪v,j⟫-⟪u,j⟫)

omit [CompleteSpace E] in
lemma core_nn (ha : 0 < a) (ha' : a < 1) (u v j : E) : 0 ≤ core a u v j := by
  have h : 0 < 1-a := sub_pos.mpr ha'
  have h1 : 0 < 1+a := by positivity
  have hz := mul_nonneg (show 0 ≤ 2*a*(1-a) by positivity)
    (sq_nonneg ‖(1+a) • u-a • j‖)
  have hw := sq_nonneg ‖((1-a)*(1+a)) • v+(2*a^2) • j‖
  simp only [norm_sub_sq_real,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,abs_of_pos h1,abs_of_pos ha,
    abs_of_pos (show 0 < (1-a)*(1+a) by positivity),
    abs_of_pos (show 0 < 2*a^2 by positivity)] at hz hw
  apply nonneg_of_mul_nonneg_left _ h1
  unfold core
  linarith only [hz,hw,mul_nonneg (mul_nonneg (sq_nonneg a) h1.le) (sq_nonneg ‖j‖)]

def slack (B : Sector E) (i j : E) :=
  B.f i-B.f j-⟪B.g j,i-j⟫-‖B.g i-B.g j‖^2/2
omit [CompleteSpace E] in
lemma slack_nn (B : Sector E) (i j : E) : 0 ≤ slack B i j := by
  unfold slack
  linarith only [B.interp i j]

set_option maxHeartbeats 1200000 in
omit [CompleteSpace E] in
lemma slack_id (B : Sector E) (x w : E) (a : ℝ) :
    4*a*(1-a)*(1+a)*(B.f w+⟪(1-a) • x-B.g x,w⟫) +
    (1-a)^2*(1+a)*‖w-a • x‖^2 + 4*a^2*(1+a)*(a*B.f x-B.f (a • x)) =
    core a (B.g w-a • B.g x) (w-a • x+(2*a) • (x-B.g x)) (B.g (a • x)-a • B.g x) +
    4*a^2*(1-a)*(B.slack w x+B.slack w (a • x)) +
    4*a*(1-a)^2*B.slack w 0 + 8*a^3*B.slack x (a • x) + 4*a^2*(1-a)^2*B.slack x 0 := by
  unfold core slack
  simp only [B.val,B.grad,sub_zero,inner_zero_left,norm_add_sq_real,norm_sub_sq_real,
    inner_add_left,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_self_eq_norm_sq,real_inner_comm]
  ring

omit [CompleteSpace E] in
lemma joint (B : Sector E) (x w : E) (ha : 0 < a) (ha' : a < 1) :
    0 ≤ 4*a*(1-a)*(B.f w+⟪(1-a) • x-B.g x,w⟫) +
    (1-a)^2*‖w-a • x‖^2 + 4*a^2*(a*B.f x-B.f (a • x)) := by
  have h := sub_pos.mpr ha'
  have h1 : 0 < 1+a := by positivity
  apply nonneg_of_mul_nonneg_left _ h1
  have e := B.slack_id x w a
  have h2 := core_nn ha ha' (B.g w-a • B.g x)
    (w-a • x+(2*a) • (x-B.g x)) (B.g (a • x)-a • B.g x)
  have ht := B.slack_nn w x
  have hu := B.slack_nn w (a • x)
  have hv := B.slack_nn w 0
  have hj := B.slack_nn x (a • x)
  have hk := B.slack_nn x 0
  refine le_trans ?_ e.symm.le |>.trans (le_of_eq ?_)
  · positivity
  ring

omit [CompleteSpace E] in
theorem last (B : Sector E) (x w : E) (hℓ : ℓ ≤ 1) (ha : 0 < a) (ha' : a < 1)
    (hab : β = 1-a) {r : ℝ} (hr : β-ℓ-ℓ*a ≤ 2*a*r) :
    0 ≤ β*(B.part ℓ β x w+r*Split.sqdist (a • x) w) -
      a*B.part ℓ β x (a • x)+a^2*B.part ℓ β x x := by
  subst β
  have h := sub_pos.mpr ha'
  have hp := mul_nonneg (sub_nonneg.mpr hℓ) (B.joint x w ha ha')
  have hs := mul_nonneg (mul_nonneg h.le (sub_nonneg.mpr hr)) (sq_nonneg ‖w-a • x‖)
  apply nonneg_of_mul_nonneg_left _ ha
  unfold part slope Split.sqdist
  simp only [norm_sub_sq_real,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_pow,real_inner_comm,
    real_inner_self_eq_norm_sq] at hp hs ⊢
  linarith only [hp,hs]

end Sector
#print axioms Sector.last
end PL01.Family.PG
