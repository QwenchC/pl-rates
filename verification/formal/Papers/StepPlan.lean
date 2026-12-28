import Papers.StepWidth
import Papers.StepTail
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

def toll (L : ℝ) (n : ℕ) := 12*L*(n+1)

structure Constants (N : ℕ) where
  L : ℝ
  β : ℝ
  κ : ℝ
  η : ℝ
  J : ℝ
  Q : ℝ
  K : ℝ
  B : ℝ
  enough : 2≤N
  large : 4*weight N < L
  positive : 4≤L
  rate : 0<β
  slow : 16*L*β=1
  spent : 0<κ
  clip : 4*L^2*κ=β
  radius : 0<η
  small : η≤1
  tiny : toll L N*η ≤ 1/2
  cost : J=toll L N+(N+1:ℝ)*N*(3*L)
  lengths : Q=(N+1:ℝ)*N*L+J
  central : B=widthB N (N/2)
  damping : K=2*Q^2/B^2+(J/B)^2/κ

def constants (hn : 2≤N) : Constants N := by
  let L := 4*weight N+4
  have hw := weight_bound (by omega : 0<N)
  have hl : 4≤L := by unfold L;linarith
  have hp : 0<L := by linarith
  let β := 1/(16*L)
  let κ := β/(4*L^2)
  let J := toll L N+(N+1:ℝ)*N*(3*L)
  let Q := (N+1:ℝ)*N*L+J
  let B := widthB N (N/2)
  let η := min 1 (1/(2*toll L N))
  have ht : 0< toll L N := by unfold toll;positivity
  exact ⟨L,β,κ,η,J,Q,2*Q^2/B^2+(J/B)^2/κ,B,hn,by unfold L;linarith,
    hl,by unfold β;positivity,by unfold β;field_simp,by unfold κ β;positivity,
    by unfold κ;field_simp,by unfold η;positivity,min_le_left _ _,by
      apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le)
      apply le_of_eq;field_simp,rfl,rfl,rfl,rfl⟩

end PL01.Family.Coin.Fixed.Core.Steps
