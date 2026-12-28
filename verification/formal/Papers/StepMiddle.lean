import Papers.StepPrices
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

lemma off_next (i j : ℕ) :
    (off (i+1) j:ℝ) = off i j+(if j≤ i then (1:ℝ) else 0)-
      (if i+1<j then (1:ℝ) else 0) := by
  split_ifs with h h'
  · omega
  · rw [show off (i+1) j=off i j+1 by unfold off;omega];push_cast;ring
  · rw [show off i j=off (i+1) j+1 by unfold off;omega];push_cast;ring
  rw [show off i j=off (i+1) j by unfold off;omega];ring

lemma past_sum (hi : i<N) :
    ∑ j ∈ Finset.range (i+1),wt N j=past i := by
  induction i with
  | zero => simp [past,wt_zero]
  | succ i ih =>
    rw [Finset.sum_range_succ,ih (by omega),Core.inside hi,past_next]

lemma prefix_long (hi : i<N) :
    ∑ j ∈ Finset.range (N+1),wt N j*(if j≤ i then (1:ℝ) else 0)=past i := by
  rw [←past_sum hi]
  simp only [mul_ite,mul_one,mul_zero,←Finset.sum_filter]
  congr 1
  ext j
  simp;omega

lemma width_delta (hi : i+1<N) :
    width N (i+1)=width N i+2*(i:ℝ)+2-N := by
  have he j : (off (i+1) j:ℝ) = off i j+(if j≤ i then (1:ℝ) else 0)+
      (if j≤ i+1 then (1:ℝ) else 0)-1 := by
    rw [off_next]
    split_ifs <;> first | omega | ring
  simp only [width,he,mul_sub,mul_add,mul_one,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [prefix_long hi,prefix_long (show i<N by omega),sum_weights (by omega),past_next,
    past,weight]
  ring

end PL01.Family.Coin.Fixed.Core.Steps
