import Papers.SailSinc
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}

def C (a x : ℝ) := cos (a*x)
def S (a x : ℝ) := x*sinc (a*x)

@[simp] lemma C_zero (a : ℝ) : C a 0=1 := by simp [C]
@[simp] lemma S_zero (a : ℝ) : S a 0=0 := by simp [S]
@[simp] lemma C_flat (x : ℝ) : C 0 x=1 := by simp [C]
@[simp] lemma S_flat (x : ℝ) : S 0 x=x := by simp [S]

lemma wave_mul (a x : ℝ) : a*S a x=sin (a*x) := by
  rw [S,←mul_assoc]
  by_cases h : a*x=0
  · simp [h]
  rw [sinc_of_ne_zero h,mul_div_cancel₀ _ h]

lemma c_d (a x : ℝ) : HasDerivAt (C a) (-(a^2)*S a x) x := by
  convert! ((hasDerivAt_id' x).const_mul a).cos using 1
  rw [←wave_mul]
  ring

lemma s_d (a x : ℝ) : HasDerivAt (S a) (C a x) x := by
  by_cases h : a=0
  · subst a
    rw [show S 0=(fun t : ℝ => t) from funext S_flat,C_flat]
    exact hasDerivAt_id' x
  have e : S a=fun y => sin (a*y)/a := by
    funext y
    exact (eq_div_iff h).mpr (by rw [mul_comm,wave_mul])
  rw [e]
  convert! (((hasDerivAt_id' x).const_mul a).sin.div_const a) using 1
  rw [C,mul_one,mul_div_cancel_right₀ _ h]

lemma wave_sq (a x : ℝ) : C a x^2+a^2*S a x^2=1 := by
  rw [C,←mul_pow,wave_mul,cos_sq_add_sin_sq]

lemma wave_pair (a x : ℝ) : C a x*S a x=x*sinc (2*a*x) := by
  by_cases h : a=0
  · simp [h]
  apply mul_left_cancel₀ (show 2*a≠0 by positivity)
  rw [show 2*a*(x*sinc (2*a*x))=2*a*S (2*a) x from rfl,wave_mul,
    show 2*a*x=2*(a*x) by ring,sin_two_mul]
  rw [C,←wave_mul]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}

@[fun_prop] lemma C_cda {F G : E → ℝ} {r : ℕ∞ω} (hf : ContDiffAt ℝ r F x₀)
    (hg : ContDiffAt ℝ r G x₀) : ContDiffAt ℝ r (fun x => C (F x) (G x)) x₀ := by
  unfold C
  fun_prop

@[fun_prop] lemma S_cda {F G : E → ℝ} {r : ℕ∞ω} (hf : ContDiffAt ℝ r F x₀)
    (hg : ContDiffAt ℝ r G x₀) : ContDiffAt ℝ r (fun x => S (F x) (G x)) x₀ := by
  unfold S
  fun_prop

end PL01.Family.Coin.Fixed.Core.Saddle
