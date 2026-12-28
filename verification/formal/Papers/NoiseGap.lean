import Papers.NoiseLimit
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {R : Ray}

/-- The far-source constraint alone implies a uniform strict gap in the disk bound. -/
lemma penalty (F : Short R) (hj : j∈Ioc (0:ℚ) 1) :
    a*X*(Y+(j:ℝ)*R.x*X-√(Y^2+(j:ℝ)^2*X^2)) ≤ (1+(j:ℝ))*R.fee := by
  have he := F.far j hj
  have h := F.goal j hj
  have hb : β≤1 := by unfold β;linarith only [au]
  have hp : 0<(j:ℝ) := by exact_mod_cast hj.1
  simp only [Target,Cross,Ray.far,one_mul,mul_zero,zero_mul,add_zero,sub_zero] at h he
  linear_combination h+he+(1+(j:ℝ))*(F.pos j hj).1+
    (1+(j:ℝ))*(j:ℝ)*(F.pos j hj).2.2+(R.row j).r^2*hb

lemma angle_cost (F : Short R) (hj : j∈Ioc (0:ℚ) 1) :
    R.val ≤ m+√(m^2+(n*(1-a*(j:ℝ)/(1+j)))^2) +
      a*X/(1+(j:ℝ))*(√(Y^2+(j:ℝ)^2*X^2)-Y) := by
  let b := n*(1-a*(j:ℝ)/(1+j))
  have ht : m*R.u+b*R.x≤√(m^2+b^2) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by positivity)]
    linear_combination (m^2+b^2)*F.disk+sq_nonneg (m*R.x-b*R.u)
  have hp : 0<(j:ℝ) := by exact_mod_cast hj.1
  have hz : 0<1+(j:ℝ) := by positivity
  have hv : b*(1+(j:ℝ))=n*(1+(j:ℝ)-a*j) := by unfold b;field_simp
  change R.val ≤ m+√(m^2+b^2)+_
  apply le_of_mul_le_mul_right _ hz
  unfold Ray.val
  have hu := div_mul_cancel₀ (a*X) hz.ne'
  have hX : n=X^2 := rfl
  linear_combination (1+(j:ℝ))*ht+penalty F hj - R.x*hv+
    (Y-√(Y^2+(j:ℝ)^2*X^2))*hu + a*(j:ℝ)*R.x*hX

end PL01.Family.Coin.Noise
