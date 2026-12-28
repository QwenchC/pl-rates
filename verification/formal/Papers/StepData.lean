import Papers.StepReply
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

variable {R : Constants N}

def offset (A : ℝ) (G T : ℕ → E) (j : ℕ) := -bill A j+⟪G j,T j⟫
def walls (A : ℝ) (G T : ℕ → E) (n : ℕ) :=
  {w : E × ℝ | ∃ i ≤ n, w=(G i,offset A G T i)}

def gap (A : ℝ) (G T : ℕ → E) (i j : ℕ) :=
  -bill A i-(offset A G T j-⟪G j,T i⟫)

def anchor (A : ℝ) (N i j : ℕ) := if j=i then A/wt N i else 0

structure Approx (R : Constants N) (P : Submodule ℝ E) (G : ℕ → E) (Z : E)
    (A τ : ℝ) (n : ℕ) : Prop where
  mem : ∀ i≤ n, G i∈P
  norm : ∀ i≤ n, ‖G i‖≤R.L
  gram : ∀ i≤ n, ∀ j≤ n, |⟪G i,G j⟫-anchor A N i j|≤3*R.L*τ
  z : Z∈P
  pair : ∀ i≤ n, ⟪G i,Z⟫=1

structure Data (R : Constants N) (P : Submodule ℝ E) (G T : ℕ → E) (Z : E)
    (A τ : ℝ) (n : ℕ) : Prop extends Approx R P G Z A τ n where
  age : n<N
  nn : 0≤τ
  radius : τ≤R.η
  mass : ‖Z‖^2≤past n/A-R.κ*τ^2
  tip : ∀ i≤ n, T i ∈ P
  size : ∀ i≤ n, ‖T i‖≤(i+1:ℝ)*(5*R.L)
  head : T 0=G 0
  first : ‖G 0‖^2=A/half
  signs : ∀ i≤ n, ∀ j≤ n, 0 ≤ gap A G T i j
  lower : ∀ i≤ n, ∀ j≤ n, A*(off i j:ℝ)-toll R.L n*τ ≤ gap A G T i j

structure Near (R : Constants N) (C : Sheet E δ) (M : Alg E) (W : Submodule ℝ E)
    (G T : ℕ → E) (Z : E) (A τ : ℝ) (k l n : ℕ) : Prop where
  log : History C M W k l n
  data : Data R C.P G T Z A τ n
  walls : C.H=Steps.walls A G T n
  zero : C.opt 0=(δ • T 0,liftH δ A 0)
  opt : ∀ i≤ n, C.opt (query C.fn M i)=(δ • T i,liftH δ A i)
  proj : ∀ i≤ n, query C.fn M i-δ • (T i-G i)∈C.Pᗮ

end PL01.Family.Coin.Fixed.Core.Steps
