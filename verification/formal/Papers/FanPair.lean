import Papers.FanMotion
/-! Paper IV §6. Pair separation by the two scalar primitives. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

namespace Motion
variable (M : Motion ℓ p K k)


lemma at_point (L : Lens ℓ K b e A) (h : A*M.rad t=1-ℓ*b*M.angle t)
    (he : (M.angle t-b)^2=e^2*(M.rad t)^2) :
    M.primitive b e A t = k*M.U t-b*M.X t := by
  rw [primitive,U,X,mul_div_cancel₀ _ M.hk.ne']
  linear_combination -M.W t*(L.at_end (M.small t) h he)

lemma distance (hu : u<v) (h₁ : M.stationary P u) (h₂ : M.stationary P v) :
    K*(v-u)< M.rad u*|M.disp P u| + M.rad v*|M.disp P v| := by
  obtain ⟨b,e,A,L,hx,hy,hr,hs⟩ := parameters M.curve (M.small u) (M.small v)
  have h := M.primitive_bound L hu
  rw [M.at_point L hr (by rw [hx];ring),M.at_point L hs (by rw [hy];ring)] at h
  have he : k*M.U v-b*M.X v-(k*M.U u-b*M.X u)=
      e*(M.rad u*M.disp P u+M.rad v*M.disp P v) := by
    unfold stationary at h₁ h₂
    rw [hx] at h₁
    rw [hy] at h₂
    unfold disp at h₁ h₂ ⊢
    linear_combination h₁-h₂
  rw [he] at h
  have hn : e≠0 := by intro hn;rw [hn,abs_zero,mul_zero,zero_mul,zero_mul] at h;exact lt_irrefl _ h
  apply lt_of_mul_lt_mul_left _ (abs_nonneg e)
  calc
    _ = K*|e| * (v-u) := by ring
    _ < _ := h
    _ ≤ _ := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos (M.small u).pos,abs_of_pos (M.small v).pos]

lemma slope_bound (P : R2) (hu : u<v) :
    ‖M.grad P v-M.grad P u‖^2 ≤ (1-p)*(K*(v-u))^2 := by
  rw [norm2]
  change (P 0+M.R v-(P 0+M.R u))^2+(ℓ*P 1+(1-p)*k*v-(ℓ*P 1+(1-p)*k*u))^2 ≤ _
  have hr := pow_le_pow_left₀ (abs_nonneg _) (M.bound_R hu).le 2
  rw [sq_abs] at hr
  linear_combination hr+(1-p)*(v-u)^2*(M.eqn-M.curve.sq)

def loss (P : R2) (t : ℝ) := M.rad t * |M.disp P t|

lemma loss_nn (P : R2) (t : ℝ) : 0 ≤ M.loss P t :=
  mul_nonneg (M.small t).pos.le (abs_nonneg _)

theorem pair_sq (hu : u<v) (h₁ : M.stationary P u) (h₂ : M.stationary P v) :
    ‖M.grad P v-M.grad P u‖^2 ≤ (1-p)*(M.loss P u + M.loss P v)^2 := by
  apply (M.slope_bound P hu).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos M.curve.pos (sub_pos.mpr hu)).le
    (M.distance hu h₁ h₂).le _) (sub_pos.mpr M.hi).le

theorem pair (hu : u<v) (h₁ : M.stationary P u) (h₂ : M.stationary P v) :
    ‖M.grad P v-M.grad P u‖ ≤ √(1-p)*(M.loss P u + M.loss P v) := by
  have h := M.pair_sq hu h₁ h₂
  have hr := M.loss_nn P u
  have hs := M.loss_nn P v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (sub_pos.mpr M.hi).le]
  exact h

end Motion

end PL01.Family.PG.Fan
