import Papers.FixedRows
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

variable {N : ℕ} {G H M T S : ℕ → E}

def width (N : ℕ) := 4*((N:ℝ)+1)
def rise (N : ℕ) := 1+(N:ℝ)*width N
def high (N : ℕ) := 2*width N*rise N^N
def spanSize (N : ℕ) := ((N:ℝ)+1)*high N

lemma width_lo (N : ℕ) : 4 ≤ width N := by unfold width; linarith only [Nat.cast_nonneg (α:=ℝ) N]
lemma width_pos (N : ℕ) : 0 < width N := by unfold width;positivity
lemma rise_lo (N : ℕ) : 1 ≤ rise N := by unfold rise width;exact le_add_of_nonneg_right (by positivity)
lemma high_lo (N : ℕ) : 1 ≤ high N := by
  have hh := one_le_pow₀ (rise_lo N) (n:=N)
  exact one_le_mul_of_one_le_of_one_le (by linarith only [width_lo N]) hh

lemma weight_width (N : ℕ) : weight N ≤ width N := by
  unfold weight width
  linarith only [mid.2,Nat.cast_nonneg (α:=ℝ) N]

lemma high_width (N : ℕ) : width N ≤ high N := by
  unfold high
  linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (rise_lo N) (n:=N)) (width_pos N).le,
    width_pos N]

lemma high_span (N : ℕ) : high N ≤ spanSize N := by
  have hp : 0 ≤ high N := by linarith only [high_lo N]
  unfold spanSize
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hp]

lemma tail_bound (hi : i ≤ N) : tailSum N i ∈ Icc (0:ℝ) (N:ℝ) := by
  rcases hi.eq_or_lt with he|he
  · simp [he,tailSum]
  exact ⟨by linarith only [(room he).1],by linarith only [(room he).2,Nat.cast_nonneg (α:=ℝ) i]⟩

lemma ref_coeff (hi : i ≤ N) (hj : j ≤ N) : |ideal N i j| ≤ 1+2*(N:ℝ) := by
  rw [ideal]
  have ha := abs_add_le (1:ℝ) (2*wt N j*(tailSum N j-tailSum N i))
  rw [abs_one,abs_mul,abs_of_nonneg
    (show 0 ≤ 2*wt N j by linarith only [(wt_bound N j).1])] at ha
  have hx : |tailSum N j-tailSum N i| ≤ (N:ℝ) :=
    abs_sub_le_iff.mpr ⟨by linarith only [(tail_bound hj).2,(tail_bound hi).1],
      by linarith only [(tail_bound hi).2,(tail_bound hj).1]⟩
  exact ha.trans (add_le_add le_rfl (mul_le_mul (by linarith only [(wt_bound N j).2])
    hx (abs_nonneg _) (by norm_num)))

def Narrow (N : ℕ) (A : Table) := ∀ i ≤ N, ∀ j < i, |A i j| ≤ width N
lemma varied (N k l : ℕ) (ht : |t| ≤ 1) : Narrow N (vary N k l t) := by
  intro i hi j hj
  rw [vary]
  apply le_trans (abs_add_le _ _)
  have hr := ref_coeff hi (hj.le.trans hi)
  unfold width
  split <;> linarith only [hr,ht,Nat.cast_nonneg (α:=ℝ) N,abs_zero (α:=ℝ)]
lemma narrow (N : ℕ) : Narrow N (ideal N) := by
  rw [←neutral N 0 0]
  exact varied _ _ _ (by norm_num)

end Coin.Fixed
end PL01.Family
