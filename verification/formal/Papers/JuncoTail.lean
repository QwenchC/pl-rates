import Papers.JuncoSystem
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Columns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {p ℓ z t x y r : ℝ} {k n : ℕ} {L : Frame p ℓ}
variable {f g : ℕ → ℝ}

lemma radius_sum : (∑' i : ℕ, (i+1:ℝ)*((2:ℝ)/3)^i)=9 := by
  have h : ‖(2:ℝ)/3‖<1 := by norm_num
  have hs : Summable (fun i : ℕ => (i:ℝ)*((2:ℝ)/3)^i) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 h
  have hr := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤2/3) (by norm_num)
  simp only [add_mul,one_mul]
  rw [hs.tsum_add hr,tsum_coe_mul_geometric_of_norm_lt_one h,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma cap_lt (hz : z∈Icc (0:ℝ) (2/3)) : |z|<1 := by
  rw [abs_of_nonneg hz.1];linarith [hz.2]

lemma rate_bound (hf : ∀ i,|f i|≤1) (hz : z∈Icc (0:ℝ) (2/3)) :
    ‖deriv (value f) z‖≤9 := by
  have hu := conv (derivative_bound hf) (cap_lt hz)
  have hb := weighted (show |(2:ℝ)/3|<1 by norm_num)
  rw [abs_of_pos (by norm_num : (0:ℝ)<2/3)] at hb
  rw [(differentiate hf (cap_lt hz)).deriv,value]
  apply (norm_tsum_le_tsum_norm hu.norm).trans
  rw [← radius_sum]
  apply hu.norm.tsum_le_tsum _ hb
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hz.1]
  exact mul_le_mul (derivative_bound hf i) (pow_le_pow_left₀ hz.1 hz.2 i)
    (pow_nonneg hz.1 _) (by positivity)

lemma change_bound (hf : ∀ i,|f i|≤1)
    (hx : x∈Icc (0:ℝ) (2/3)) (hz : z∈Icc (0:ℝ) (2/3)) :
    |value f z-value f x|≤9*|z-x| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0:ℝ) (2/3)).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (differentiate hf (cap_lt hu)).differentiableAt)
      (fun u hu => rate_bound hf hu) hx hz

def partialValue (f : ℕ → ℝ) (x : ℝ) (n : ℕ) := ∑ i∈Finset.range n,f i*x^i

lemma truncation (hf : ∀ i,|f i|≤1) (hz : z∈Icc (0:ℝ) (2/3)) (n : ℕ) :
    |value f z-partialValue f z n|≤3*(2/3:ℝ)^n := by
  have hu := bounded_conv hf (cap_lt hz)
  have hr := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤2/3) (by norm_num)
  have hd := hr.mul_right (((2:ℝ)/3)^n)
  have hw := (summable_nat_add_iff n).mpr hu
  rw [value,partialValue,← hu.sum_add_tsum_nat_add n,add_sub_cancel_left,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hw.norm).trans ((hw.norm.tsum_le_tsum ?_ hd).trans ?_)
  · intro i
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hz.1,← pow_add]
    exact (mul_le_of_le_one_left (pow_nonneg hz.1 _) (hf _)).trans (pow_le_pow_left₀ hz.1 hz.2 _)
  rw [hr.tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma enclosure (hf : ∀ i,|f i|≤1) (hx : x∈Icc (0:ℝ) (2/3))
    (hz : z∈Icc (0:ℝ) (2/3)) (n : ℕ) :
    |value f z-partialValue f x n|≤9*|z-x|+3*(2/3:ℝ)^n :=
  (abs_sub_le _ (value f x) _).trans (add_le_add (change_bound hf hx hz) (truncation hf hx n))

end PL01.Family.PG.Transfer.Columns
