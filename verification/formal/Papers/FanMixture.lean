import Papers.FanSlope
/-! Paper IV. The PL condition for every two-point convex combination. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}


def mix (x y : R2) (s : ℝ) : R2 := (1-s) • x+s • y

lemma mix_sq (x y : R2) (s : ℝ) :
    ‖mix x y s‖^2=(1-s)*‖x‖^2+s*‖y‖^2-(1-s)*s*‖y-x‖^2 := by
  simp only [norm2,mix,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  ring

def PairBound (S : Set R2) (b : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc (0:ℝ) 1, b ≤ ‖mix x y t‖^2

namespace Motion
variable (M : Motion ℓ p K k)

lemma pair_any (h₁ : M.stationary P u) (h₂ : M.stationary P v) :
    ‖M.grad P v-M.grad P u‖^2 ≤ (1-p)*(M.loss P u+M.loss P v)^2 := by
  rcases lt_trichotomy u v with h|h|h
  · exact M.pair_sq h h₁ h₂
  · rw [h,sub_self,norm_zero,zero_pow (by decide : 2≠0)]
    exact mul_nonneg (sub_pos.mpr M.hi).le (sq_nonneg _)
  rw [norm_sub_rev,add_comm (M.loss P u)]
  exact M.pair_sq h h₂ h₁

theorem mixtures (h₁ : M.stationary P u) (h₂ : M.stationary P v)
    (hu : M.line P u=b) (hv : M.line P v=b) (hs : s ∈ Icc (0:ℝ) 1) :
    2*p*b ≤ ‖mix (M.grad P u) (M.grad P v) s‖^2 := by
  have h := M.pair_any h₁ h₂
  have h1 := M.slack h₁
  have h2 := M.slack h₂
  rw [hu] at h1; rw [hv] at h2
  have ha := hs.1
  have hb := hs.2
  have hc := sub_pos.mpr M.hi
  rw [mix_sq]
  linear_combination s*(1-s)*h - (1-s)*h1 - s*h2 +
    (1-p)*(neg_nonpos.mpr (sq_nonneg ((1-s)*M.loss P u-s*M.loss P v)))

end Motion

end PL01.Family.PG.Fan
