import Papers.GroveRaw
import Papers.SlateBounds
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g : ℂ}
set_option maxRecDepth 4000

def power (A : Grid) (z x : ℂ) (i : ℕ) := z^(i%(2*A.d))*x^(i/(2*A.d))
def value (A : Grid) (F : ℕ → ℤ) (z x : ℂ) :=
  ∑ i∈range (size A),(F i:ℂ)*power A z x i
lemma power_norm (hz : ‖z‖≤1) (hx : ‖x‖≤1) (A : Grid) (i : ℕ) :
    ‖power A z x i‖≤1 := by
  rw [power,norm_mul,norm_pow,norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hx)).trans
    (pow_le_one₀ (norm_nonneg _) hz)
lemma value_norm (hz : ‖z‖≤1) (hx : ‖x‖≤1) (A : Grid) (F : ℕ → ℤ) :
    ‖value A F z x‖≤ taxi (size A) F := by
  rw [value,taxi,Nat.cast_sum]
  refine (norm_sum_le ..).trans (sum_le_sum ?_)
  intro i hi
  rw [norm_mul,Complex.norm_intCast,abs_nat_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (power_norm hz hx _ _)
lemma value_sub (A : Grid) (F G : ℕ → ℤ) (z x : ℂ) :
    value A (fun i => F i-G i) z x=value A F z x-value A G z x := by
  simp only [value,Int.cast_sub,sub_mul,sum_sub_distrib]
lemma value_add (A : Grid) (F G : ℕ → ℤ) (z x : ℂ) :
    value A (fun i => F i+G i) z x=value A F z x+value A G z x := by
  simp only [value,Int.cast_add,add_mul,sum_add_distrib]
lemma value_scale (A : Grid) (F : ℕ → ℤ) (z x : ℂ) (n : ℕ) :
    value A (fun i => (n:ℤ)*F i) z x=n*value A F z x := by
  simp only [value,Int.cast_mul,Int.cast_natCast,mul_sum,mul_assoc]
lemma Pad.tail (H : Pad A F) (z x : ℂ) :
    Plane.value A F z x=∑ i∈range (lim A),(F i:ℂ)*power A z x i := by
  apply strip
  intro i hi h
  rw [H.high _ hi h,Int.cast_zero,zero_mul]
lemma power_eq (A : Grid) (z x : ℂ) (i j : ℕ) {k : ℕ} (hk : 2*A.d=k)
    (hi : i%k<A.d) (hj : j%k<A.d) :
    power A z x (i+j)=power A z x i*power A z x j := by
  have he : (i+j)%k=i%k+j%k := by rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega)]
  have hd : (i+j)/k=i/k+j/k := by
    apply ((Nat.div_mod_unique (by omega : 0<k)).mpr
      (show i%k+j%k+k*(i/k+j/k)=i+j ∧ i%k+j%k<k by
        rw [mul_add];have := Nat.mod_add_div i k;have := Nat.mod_add_div j k;omega)).1
  unfold power
  rw [hk,he,hd,pow_add,pow_add]
  ring

lemma value_mul (H : Pad A F) (K : Pad A G) (z x : ℂ) :
    value A (conv (lim A) F G) z x=value A F z x*value A G z x := by
  rw [H.tail,K.tail,sum_mul]
  simp_rw [mul_sum]
  rw [← conv_sum (lim A) (fun i j => (F i:ℂ)*power A z x i*((G j:ℂ)*power A z x j))]
  apply sum_congr rfl
  intro k hk
  simp only [conv,Int.cast_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  split
  next h =>
    by_cases hf : F i=0
    · simp [hf]
    by_cases hg : G j=0
    · simp [hg]
    rw [← h,Int.cast_mul,power_eq A z x i j rfl (H.low (mem_range.mp hi) hf)
      (K.low (mem_range.mp hj) hg)]
    ring
  simp

end PL01.Family.TwoQuery.Slate.Plane
