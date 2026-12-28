import Papers.FlowStep
/-! The comparison principle on two independent time grids. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Flow
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {a m t s u v r b x y : ℝ} {F : Smooth E} {S : Set (Site E)}
variable {P Q : ℕ → E × ℝ} {i j n : ℕ}
variable {K : Set (E × ℝ)} {U V Z W : E × ℝ}
omit [CompleteSpace E]

lemma gap (ht : 0 < t) (hs : 0 < s) (hm : m ≤ 1/2)
    (h1 : Link m t K U V) (h2 : Link m s K W Z) :
    (s+t-t*s)*‖V.1-Z.1‖^2 ≤ s*‖U.1-Z.1‖^2+t*‖V.1-W.1‖^2 := by
  obtain ⟨g,he,hg⟩ := h1.witness
  obtain ⟨f,hf,hf'⟩ := h2.witness
  have h3 := hg.weak h2.at_v
  have h4 := hf'.weak h1.at_v
  rw [norm_sub_rev Z.1 V.1,← neg_sub V.1 Z.1,inner_neg_right] at h3
  have h5 : -‖V.1-Z.1‖^2 ≤ 2*(⟪g,V.1-Z.1⟫-⟪f,V.1-Z.1⟫) := by
    linarith only [h3,h4,mul_le_mul_of_nonneg_right hm (sq_nonneg ‖V.1-Z.1‖)]
  rw [show U.1-Z.1=t • g+(V.1-Z.1) by rw [← he];abel,
    show V.1-W.1=V.1-Z.1-s • f by rw [← hf];abel,norm_add_sq_real,
    norm_sub_sq_real (V.1-Z.1) (s • f),real_inner_smul_left,real_inner_smul_right,
    real_inner_comm f (V.1-Z.1)]
  linarith only [mul_le_mul_of_nonneg_left h5 (mul_pos hs ht).le,
    mul_nonneg hs.le (sq_nonneg ‖t • g‖),mul_nonneg ht.le (sq_nonneg ‖s • f‖)]

def joint (t s : ℝ) := t*s/(s+t)
lemma joint_pos (ht : 0 < t) (hs : 0 < s) : 0 < joint t s := by unfold joint;positivity

lemma fourth {z : ℝ} (ht : 0 < t) (hs : 0 < s) (ht1 : t < 1) (hs1 : s < 1)
    (h : (s+t-t*s)*z^2 ≤ s*x^2+t*y^2) :
    (s+t)*z^4 ≤ exp (4*joint t s)*(s*x^4+t*y^4) := by
  let w := joint t s
  have he : (s+t)*w=t*s := by unfold w joint;field_simp
  have hw : 0 < w := joint_pos ht hs
  have hw' : w ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < s+t by positivity)
    rw [he];nlinarith
  have lo : 1 ≤ (1-w)*exp (2*w) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*w)) (by linarith : 0 ≤ 1-w))
    nlinarith
  have h1 : (s+t)*z^2 ≤ exp (2*w)*(s*x^2+t*y^2) := by
    calc
      _ ≤ (s+t)*z^2*((1-w)*exp (2*w)) := le_mul_of_one_le_right (by positivity) lo
      _ = exp (2*w)*((s+t-t*s)*z^2) := by rw [← he];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow (exp _),← Real.exp_nat_mul] at h2
  simp only [Nat.cast_ofNat,show (2:ℝ)*(2*w)=4*w by ring] at h2
  apply le_of_mul_le_mul_left _ (show 0 < s+t by positivity)
  change _ ≤ _*(exp (4*w)*_)
  linarith only [h2,show 0 ≤ exp (4*w)*s*t*(x^2-y^2)^2 by positivity]

end PL01.Family.Interp.Flow
