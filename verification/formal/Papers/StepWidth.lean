import Papers.StepMiddle
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

lemma width_explicit (hi : i<N) :
    width N i=width N 0+(i:ℝ)*(i+1-(N:ℝ)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [width_delta hi,ih (by omega),Nat.cast_succ]
    ring

lemma middle (hn : 2≤N) : N/2<N := by omega

lemma least (hn : 2≤N) (hi : i<N) : width N (N/2) ≤ width N i := by
  rw [width_explicit (middle hn),width_explicit hi]
  rcases lt_or_ge i (N/2) with h|h
  · have h1 : (i:ℝ)≤↑(N/2:ℕ) := by exact_mod_cast h.le
    have h2 : (i:ℝ)+↑(N/2:ℕ)+1≤N := by exact_mod_cast (show i+N/2+1≤N by omega)
    linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have h1 : (↑(N/2:ℕ):ℝ)≤ i := by exact_mod_cast h
  have h2 : (N:ℝ)≤ i+↑(N/2:ℕ)+1 := by exact_mod_cast (show N≤ i+N/2+1 by omega)
  linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

lemma off_le (hi : i<N) (hj : j≤N) : (off i j:ℝ) ≤ N := by
  exact_mod_cast (show off i j≤N by unfold off;omega)

lemma wt_le (N i : ℕ) : wt N i ≤ 1 := (wt_bound N i).2

end PL01.Family.Coin.Fixed.Core.Steps
