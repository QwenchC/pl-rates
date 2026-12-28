import Papers.CairnCoords
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}

def pole := quad (1/X) (1/Y) (1/X) 0
def edge (γ s : ℝ) := quad 0 0 (X*(1-γ*s^2)) 0
def extra (q r : ℝ) := quad 0 (bill q r/Y) (-(bill q r)/(a*X)) 0
def barrier (γ s q r : ℝ) := edge γ s+(s*q) • e₃+s^2 • extra q r
def push (p t : ℝ) := quad 0 (p/Y) (-t/(a*X)) 0

variable (D : Deck)
def horiz (γ : ℝ) := D.S.data.α/M-γ-X*D.S.data.U/Y-D.S.data.Xc
def vert (γ : ℝ) := -γ-Y*D.S.c/X
def amplitude (γ s : ℝ) := X*(1+s^2*D.horiz γ)
def spike (γ s : ℝ) :=
  quad (D.amplitude γ s) (s^2*X*D.S.data.U) (s^2*X*D.S.data.Xc) 0
def tail (γ s : ℝ) := quad 0 (Y*(1+s^2*D.vert γ)) (s^2*Y*D.S.c) 0
def diff (γ s : ℝ) := D.tail γ s-D.spike γ s

def plane (γ s : ℝ) (i : D.Id) := D.spike γ s+D.split s i • D.diff γ s+
    (s*D.alt i) • e₃+s^2 • push (D.pay i) (D.rel i)

def track (s : ℝ) (ρ : D.Id → ℝ) := D.b₀ ρ-s*D.clock ρ/M
def balance (ρ : D.Id → ℝ) := push (avg ρ D.pay) (D.Pbar ρ)
def reply (γ s : ℝ) (ρ : D.Id → ℝ) := D.spike γ s+D.track s ρ • D.diff γ s+
    (s*D.Rbar ρ) • e₃+s^2 • D.balance ρ

def billAt (γ s : ℝ) (ρ : D.Id → ℝ) (i : D.Id) :=
  D.slow i+D.track s ρ*⟪push (D.pay i) (D.rel i),D.diff γ s⟫+
    D.Rbar ρ*D.alt i+s^2*⟪push (D.pay i) (D.rel i),D.balance ρ⟫

lemma spike_base (γ : ℝ) : D.spike γ 0=quad X 0 0 0 := by simp [spike,amplitude]
lemma tail_base (γ : ℝ) : D.tail γ 0=quad 0 Y 0 0 := by simp [tail]
lemma spike_axis (γ s : ℝ) : ⟪D.spike γ s,e₀⟫=D.amplitude γ s := by rw [spike,quad_e₀]
lemma edge_base (γ : ℝ) : edge γ 0=quad 0 0 X 0 := by simp [edge]

lemma billAt_zero (γ : ℝ) (ρ : D.Id → ℝ) (i : D.Id) :
    D.billAt γ 0 ρ i=D.curve ρ i := by
  simp only [billAt,track,diff,D.tail_base,D.spike_base,inner_sub_right,push,dot_quad,
    curve,zero_mul,mul_zero,zero_div,sub_zero,zero_pow (by norm_num : 2≠0),add_zero,zero_add,
    div_mul_cancel₀ _ yp.ne']

def sample (γ : ℝ) : Sample D where
  adj := D.billAt γ
  start := D.billAt_zero γ
  cont i := by
    unfold billAt track b₀ clock Rbar balance push Pbar avg diff tail spike amplitude
    fun_prop

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
