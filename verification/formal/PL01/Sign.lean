import PL01.LowArc
/-! Positivity of the critical-step derivative numerator. The quadratic
lower bound from the geometric comparison replaces an auxiliary root curve. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01
variable {a v z t : ℝ}

lemma critical_test (ha : 0 < a) (z : ℝ) :
    0 < critical a z ↔
    4*(b a-1)*(root a z)^2 - 3*b a + 4*(b a+z^2)*(root a z)*z +
      (1-3*b a)*z^2+z^4 > 0 := by
  have hb := bpos ha
  have hr := rho_pos ha z
  have hm := Mpos z
  have ht := Mpos (2*root a z+z)
  rw [critical,sub_pos,lt_div_iff₀ hm,← sq_lt_sq₀ (by positivity) (by positivity),
    mul_pow,mul_pow,Msq,Msq,rho,ratio_sq ha]
  field_simp
  constructor <;> intro h <;> linarith only [h]

lemma critical_pos (ha : 0 < a) (hz : 0 ≤ z) : 0 < critical a z := by
  have h := (critical_test ha 0).mp (critical_zero_pos ha)
  have hv := (root_increasing ha).monotoneOn (le_refl (0:ℝ)) hz hz
  have h1 := pow_le_pow_left₀ (root_pos ha le_rfl).le hv 2
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (b_gt ha).le)
  have h3 := mul_le_mul_of_nonneg_right (root_gt ha hz).le (mul_nonneg (bpos ha).le hz)
  have h4 := mul_nonneg (sq_nonneg z) (mul_nonneg (root_pos ha hz).le hz)
  apply (critical_test ha z).mpr
  linarith only [h,h2,h3,h4,mul_nonneg (bpos ha).le (sq_nonneg z),sq_nonneg z,sq_nonneg (z^2)]

theorem critical_case (ha : 0 < a) (hz : 0 ≤ z) : Nonempty (Pattern a (critical a z) (rho a z)) :=
  critical_pattern ha hz (critical_pos ha hz).le (critical_lt_one ha hz).le

lemma critical_le_rho (ha : 0 < a) (hz : 0 ≤ z) : critical a z ≤ rho a z := by
  obtain ⟨C⟩ := critical_case ha hz
  exact (sq_le_sq₀ C.step C.rpos.le).mp C.d_bound

lemma M_gap (hz : 0 ≤ z) (ht : 0 < t) :
    (z*t-1)*(M t+M z)^2 < z*t*(t+z)^2 := by
  have h1 : z < M z := (sq_lt_sq₀ hz (Mpos _).le).mp (by rw [Msq];linarith)
  have h2 : t < M t := (sq_lt_sq₀ ht.le (Mpos _).le).mp (by rw [Msq];linarith)
  have h3 : 0 < M t*M z+1-z*t := by
    linarith only [mul_lt_mul_of_pos_left h1 ht,mul_lt_mul_of_pos_right h2 (Mpos z)]
  have he : z*t*(t+z)^2-(z*t-1)*(M t+M z)^2 = (M t*M z+1-z*t)^2 := by
    linear_combination -(M z^2+z*t-1)*Msq t -(t^2+z*t)*Msq z
  linarith only [he,pow_pos h3 2]

lemma M_difference (v z : ℝ) : (M (2*v+z)-M z)*(M (2*v+z)+M z) = 2*v*(2*v+z+z) := by
  rw [mul_comm,← sq_sub_sq,Msq,Msq]
  ring

lemma critical_gap (ha : 0 < a) (hz : 0 ≤ z) :
    rho a z * root a z * (2*root a z+z+z) ≤ M z*(M (2*root a z+z)+M z) := by
  have h := critical_le_rho ha hz
  have hh : rho a z*(M (2*root a z+z)-M z) ≤ 2*M z := by
    linarith only [critical_eq a z,mul_le_mul_of_nonneg_right h (Mpos z).le]
  linarith only [mul_le_mul_of_nonneg_right hh
    (add_pos (Mpos (2*root a z+z)) (Mpos z)).le,congrArg (fun x => rho a z*x)
      (M_difference (root a z) z)]

def S (a z v : ℝ) := b a*(v+z)*(1+z^2)-2*(b a-1)*v^2*z

lemma S_id (a z v : ℝ) : (v+z)*S a z v =
    (b a+v^2)*(1+z^2)*z*(2*v+z) - (b a+z^2)*v^2*(z*(2*v+z)-1) := by
  unfold S
  ring

theorem S_pos (ha : 0 < a) (hz : 0 ≤ z) : 0 < S a z (root a z) := by
  let v := root a z
  let t := 2*v+z
  have hv : 0 < v := root_pos ha hz
  have ht : 0 < t := by unfold t;positivity
  have hr := rho_pos ha z
  have hm := Mpos z
  have hb := bpos ha
  have h₁ : (rho a z)^2 *v^2*(z*t-1) < (1+z^2)*z*t := by
    rcases lt_or_ge (z*t) 1 with h|h
    · exact lt_of_lt_of_le (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h))
        (by positivity)
    have h2 : rho a z*v*(t+z) ≤ M z*(M t+M z) := critical_gap ha hz
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow (M z),Msq] at h3
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (t+z)^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h),
      mul_lt_mul_of_pos_left (M_gap hz ht) (by positivity : 0 < 1+z^2)]
  rw [rho,ratio_sq ha] at h₁
  change (b a+z^2)/(b a+v^2)*v^2*(z*t-1) < _ at h₁
  field_simp at h₁
  apply pos_of_mul_pos_right _ (show 0 ≤ v+z by positivity)
  change 0 < (v+z)*S a z v
  rw [S_id,sub_pos]
  unfold t at h₁
  linarith only [h₁]

#print axioms S_pos
end PL01
