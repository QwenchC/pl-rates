import Papers.CragSetup
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}
variable {S : Spec} {T : Set Tick} {L R X Y Z : Tick}

namespace Spec
variable (S : Spec)
def step (X : Tick) (t : ℝ) := Mean.join S.ell (S.k X) (Mean.radius X.pt) S.star t

lemma step_normal (X : Tick) (t : ℝ) :
    S.step X t=node S.ell (Mean.level S.ell (S.step X t)) (Mean.radius (S.step X t)) := by
  simp only [step,Mean.join,S.level_node]
  rfl
lemma r_step (X : Tick) (t : ℝ) :
    Mean.radius (S.step X t)=(1-t)*Mean.radius X.pt+t*Mean.radius S.star := rfl
lemma k_step (X : Tick) (t : ℝ) :
    Mean.level S.ell (S.step X t)=ramp (S.k X) S.K (Mean.radius X.pt) (Mean.radius S.star) t := by
  rw [step,Mean.join,S.level_node];rfl
lemma valid_step (h : S.good X) (hn : S.normal X) (he : S.ahead X)
    (ht : t∈Icc (0:ℝ) 1) : Stable S.c S.data S.star (S.step X t) := by
  have h₀ := h.toAdmissible
  rw [show X.pt=node _ _ _ from hn] at h₀
  exact join_ok S.valid S.anchor h₀ (S.regular he) ht

lemma step_inc (X : Tick) (z : ℝ) (ht : t∈Ioc (0:ℝ) 1) {b : ℝ}
    (h : b+S.diff z (Mean.radius X.pt)≤S.k X) (he : b+S.diff z (Mean.radius S.star)<S.K) :
    b+S.diff z (Mean.radius (S.step X t))<Mean.level S.ell (S.step X t) := by
  rw [S.k_step,S.r_step,ramp]
  have ha := au.trans S.stiff
  have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg (Mean.radius S.star-Mean.radius X.pt)))
    (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2))
  unfold diff at *
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2),
    mul_lt_mul_of_pos_left he ht.1,hh]

lemma step_ahead (X : Tick) (he : S.ahead X) (ht : t∈Ico (0:ℝ) 1) :
    Mean.level S.ell (S.step X t)+S.diff (Mean.radius (S.step X t)) (Mean.radius S.star)<S.K := by
  rw [S.k_step,S.r_step,ramp]
  have h₀ := mul_nonneg (mul_nonneg (add_pos ap S.pos).le (sq_nonneg (Mean.radius S.star-Mean.radius X.pt)))
    (mul_nonneg ht.1 (sub_nonneg.mpr ht.2.le))
  unfold ahead diff at *
  linarith only [h₀,mul_lt_mul_of_pos_left he (sub_pos.mpr ht.2)]

lemma step_width (X : Tick) (ht : t∈Icc (0:ℝ) 1) :
    Mean.level S.ell (S.step X t)-S.k X≤ t*S.gap X := by
  rw [S.k_step,ramp,gap]
  have h₀ := mul_nonneg (mul_nonneg ap.le (sq_nonneg (Mean.radius S.star-Mean.radius X.pt))) ht.1
  linarith only [h₀,mul_nonneg h₀ (sub_nonneg.mpr ht.2)]

lemma step_tail (h : Y.pt=S.step X t) : S.gap Y=(1-t)*S.gap X := by
  rw [gap,gap,show S.k Y=Mean.level S.ell Y.pt from rfl,h,S.k_step,S.r_step,ramp]
  ring
end Spec

end PL01.Family.Coin.Noise.OracleGame.Ladder
