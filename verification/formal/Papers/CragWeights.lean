import Papers.CragRules
import Papers.CragMean
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}

open Finset
namespace Deck
variable (D : Deck)
def slow (i : D.Id) := D.weight i*D.fee i
def pay (i : D.Id) := D.weight i*D.P i
def alt (i : D.Id) := D.weight i*D.R₀ i
def b₀ (ρ : D.Id → ℝ) := avg ρ D.weight
def Rbar (ρ : D.Id → ℝ) := avg ρ D.alt
def Pbar (ρ : D.Id → ℝ) := avg ρ D.rel
def clock (ρ : D.Id → ℝ) := avg ρ D.time
def score (ρ : D.Id → ℝ) (x : ℝ) (i : D.Id) :=
  D.weight i*x + D.slow i+D.b₀ ρ*D.pay i+D.Rbar ρ*D.alt i
def target (b : ℝ) := a*X*((1-b)*D.S.data.Xc*X+b*D.S.c*Y-
   D.S.c*√((1-b)^2*X^2+b^2*Y^2))
def threshold (ρ : D.Id → ℝ) := D.Pbar ρ+β*(D.Rbar ρ)^2/D.b₀ ρ
def worked (ρ : D.Id → ℝ) := D.target (D.b₀ ρ)-D.ε≤D.threshold ρ
def motion (ρ : D.Id → ℝ) (x : ℝ) (i : D.Id) :=
  D.fee i+D.P i+D.Rbar ρ*D.R₀ i+x*D.time i

variable {D}
structure Ordinary (ρ : D.Id → ℝ) (x : ℝ) : Prop where
  prob : Prob ρ
  minimum : ∀ i,avg ρ (D.score ρ x)≤D.score ρ x i

structure AtBend (ρ : D.Id → ℝ) (x : ℝ) : Prop where
  prob : Prob ρ
  full : ∀ i,0<ρ i → D.weight i=1
  nonneg : 0≤x
  minimum : ∀ i,D.weight i=1 → avg ρ (D.motion ρ x)≤D.motion ρ x i

variable (D)
lemma avg_paid (ρ : D.Id → ℝ) :
    D.Pbar ρ=avg ρ D.pay+D.S.data.α*avg ρ (fun i => D.weight i*D.J i) := by
  rw [Pbar,←avg_scale,←avg_add]
  congr 1
  funext i
  unfold rel addP pay
  ring
lemma head_score (ρ : D.Id → ℝ) (x : ℝ) : D.score ρ x D.head=0 := by
  simp [score,slow,pay,alt,D.head_weight]
lemma last_score (ρ : D.Id → ℝ) (x : ℝ) : D.score ρ x D.last=x+D.cost := by
  simp [score,slow,pay,alt,D.last_weight,D.zero_pt.1,D.zero_pt.2.1,D.zero_pt.2.2]
lemma avg_weight {ρ : D.Id → ℝ} (h : Prob ρ) : D.b₀ ρ∈Icc (0:ℝ) 1 :=
  ⟨h.ge fun i _ => (D.weight_mem i).1,h.le fun i _ => (D.weight_mem i).2⟩
lemma clock_mem {ρ : D.Id → ℝ} (h : Prob ρ) : D.clock ρ∈Icc (0:ℝ) D.R.time :=
  ⟨h.ge fun i _ => D.time_nn i,h.le fun i _ => D.time_max i⟩
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
