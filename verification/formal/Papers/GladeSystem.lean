import Papers.GladeDual
open Real Set Filter Finset
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Ladder
variable {ι κ₀ : Type} [Fintype ι] [Fintype κ₀]
variable {f g ρ q v w u : ι → ℝ} {x y z c d b r s t e u₀' ℓ α m₁ : ℝ}

/-- A finite family. Left labels may be used at a bend, right labels have positive indices. -/
structure Chart (ι κ₀ : Type) where
  far : ι
  loc : κ₀ → ℚ
  pos : ∀ i,0<loc i

structure Book (ι κ₀ : Type) where
  L : ι ⊕ κ₀ → ℝ
  P : ι ⊕ κ₀ → ℝ
  R : ι ⊕ κ₀ → ℝ
  time : ι → ℝ
  α : ℝ
  U : ℝ
  x : ℝ
  depth : ℝ
  pad : ℝ

namespace Chart
variable (J : Chart ι κ₀)
def idx : ι ⊕ κ₀ → ℝ := Sum.elim (fun _ => 0) (fun i => J.loc i)
def B : ι ⊕ κ₀ := Sum.inl J.far
omit [Fintype ι] [Fintype κ₀]
lemma zero : J.idx J.B=0 := rfl
lemma nonneg (i : ι ⊕ κ₀) : 0≤J.idx i := by
  cases i with
  | inl => exact le_rfl
  | inr i => exact (show 0<(J.loc i:ℝ) by exact_mod_cast J.pos i).le
end Chart

namespace Book
variable (M : Book ι κ₀)
def fee (J : Chart ι κ₀) := M.L J.B
def ax (b : ℝ) (i : ι ⊕ κ₀) := M.L i+b*M.P i
def zcost (i : ι) := M.L (.inl i)+M.P (.inl i)
def rad (i : ι) := M.R (.inl i)
def zprice (i : ι) := M.P (.inl i)
def reward (c : ℝ) (J : Chart ι κ₀) :=
  Noise.L*√M.depth-(M.fee J+2*M.pad)-2*a*(M.α+M.pad)+m*(M.U+c)+n*M.x

def innerCost (b : ℝ) (ρ : ι ⊕ κ₀ → ℝ) := cost (M.ax b) M.R b ρ
def value (b : ℝ) (j : ι ⊕ κ₀) := M.ax b j+b*M.R j^2/2
def barrier (c b : ℝ) :=
  a*X*(b*c*Y+(1-b)*M.x*X-c*√(b^2*Y^2+(1-b)^2*X^2))

def mixLimit (J : Chart ι κ₀) (b : ℝ) (i : κ₀) := min (b*J.loc i) (1-b)
def mixValue (J : Chart ι κ₀) (b : ℝ) (i : κ₀) :=
  let z := b*(J.loc i:ℝ)
  let t := mixLimit J b i
  z*((z-t)*M.ax b J.B+t*M.ax b (.inr i))+b*(t*M.R (.inr i))^2/2

def Position (J : Chart ι κ₀) (b : ℝ) (ρ : ι ⊕ κ₀ → ℝ) :=
  b*(1+OracleGame.Ladder.avg ρ J.idx)≤1 ∧
  (∀ i,M.innerCost b ρ≤M.value b (.inl i)) ∧
  ∀ i,(b*J.loc i)^2*M.innerCost b ρ≤M.mixValue J b i

def GoodAt (J : Chart ι κ₀) (c b : ℝ) (ρ : ι ⊕ κ₀ → ℝ) :=
  M.barrier c b < b*(OracleGame.Ladder.avg ρ M.P+β*(OracleGame.Ladder.avg ρ M.R)^2+M.α*OracleGame.Ladder.avg ρ J.idx)+M.pad

def motion (x : ℝ) (ρ : ι → ℝ) (i : ι) :=
  (1-x)*(M.zcost i+OracleGame.Ladder.avg ρ M.rad*M.rad i)+x*M.time i
def Select (x : ℝ) (ρ : ι → ℝ) :=
  ∀ i, OracleGame.Ladder.avg ρ (M.motion x ρ) ≤ M.motion x ρ i
def GoodTurn (x : ℝ) (ρ : ι → ℝ) :=
  0<OracleGame.Ladder.avg ρ M.zprice+β*(OracleGame.Ladder.avg ρ M.rad)^2+M.pad ∧
    M.depth*(1-x)<OracleGame.Ladder.avg ρ M.time*(1-x)+Noise.M*x

structure Sound (J : Chart ι κ₀) (c : ℝ) : Prop where
  cp : 0<c
  dp : 0<M.depth
  ep : 0<M.pad
  α : 0≤M.α
  disk : M.U^2+M.x^2<c^2
  ll : ∀ i,0≤M.L i
  rr : ∀ i,0≤M.R i
  start : M.time J.far=0
  farP : M.P J.B=0
  farR : M.R J.B=0
  ordinary : ∀ b∈Icc (0:ℝ) 1,∀ ρ,Prob ρ → M.Position J b ρ → M.GoodAt J c b ρ
  turn : ∀ x∈Icc (0:ℝ) 1,∀ ρ,Prob ρ → M.Select x ρ → M.GoodTurn x ρ
end Book

end PL01.Family.Coin.Noise.Compute
