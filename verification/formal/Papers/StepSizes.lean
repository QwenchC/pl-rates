import Papers.StepScale
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

namespace Scale

variable {R : Constants N}
variable (d : Scale R δ A)
include d

lemma Ap : 0<A := zero_lt_one.trans_le d.unit
lemma short : A≤R.L := by linarith only [d.unit,d.top]
lemma slow : 16*A*R.β ≤ 1 := by
  linarith only [R.slow,mul_le_mul_of_nonneg_right d.short R.rate.le]

lemma floor (hn : n<N) : liftH δ A n ∈ Icc (1/2:ℝ) 1 := by
  have hp := bill_nn d.Ap n
  have hh : bill A n ≤ A*weight N := mul_le_mul_of_nonneg_left (past_le hn) d.Ap.le
  unfold liftH
  exact ⟨by linarith only [d.budget,mul_le_mul_of_nonneg_left hh (sq_nonneg δ)],
    sub_le_self _ (by positivity)⟩

lemma size_norm (_ha : 0≤a) (h : a^2 ≤ 2*A) : a≤R.L := by
  nlinarith only [h,d.top,R.positive]

omit [FiniteDimensional ℝ E] in
lemma unit_length (hn : ‖e‖=1) :
    ‖√(A/half) • e‖^2=A/half ∧ ‖√(A/half) • e‖≤R.L := by
  have ha := div_pos d.Ap half_pos
  have hp := norm_axis ha hn
  refine ⟨hp,d.size_norm (norm_nonneg _) ?_⟩
  rw [hp,div_le_iff₀ half_pos]
  linarith only [mul_le_mul_of_nonneg_left mid.1 d.Ap.le]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma cap_norm (hn : n<N) (h : ‖Z‖^2≤past n/A-R.κ*τ^2) : ‖Z‖ ≤ 1 := by
  have hm := (div_le_div_of_nonneg_right (past_le hn) d.Ap.le).trans d.cap
  nlinarith only [h,hm,mul_nonneg R.spent.le (sq_nonneg τ)]
end Scale

namespace Constants
variable (R : Constants N)
lemma taxes (hn : n≤N) (ht : 0≤τ) (he : τ≤R.η) : toll R.L n*τ ≤ 1/2 := by
  apply le_trans _ R.tiny
  apply mul_le_mul _ he ht (R.toll_pos N).le
  unfold toll
  have := R.Lp
  gcongr

lemma short (ht : 0≤τ) (he : τ≤R.η) : 3*R.L*τ ≤ 1/2 := by
  apply le_trans _ (R.taxes (Nat.zero_le N) ht he)
  apply mul_le_mul_of_nonneg_right _ ht
  rw [toll,Nat.cast_zero]
  linarith only [R.Lp]
end Constants

end PL01.Family.Coin.Fixed.Core.Steps
