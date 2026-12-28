import Papers.CragBracket
import Papers.DuneResult
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean Micro
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open Finset
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}

namespace Deck
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}

def split (D : Deck) (s : ℝ) (i : D.Id) := D.weight i-s*D.time i/M
def curve (D : Deck) (ρ : D.Id → ℝ) (i : D.Id) :=
  D.slow i+D.b₀ ρ*D.pay i+D.Rbar ρ*D.alt i

structure Sample (D : Deck) where
  adj : ℝ → (D.Id → ℝ) → D.Id → ℝ
  cont : ∀ i,Continuous (fun z : ℝ × (D.Id → ℝ) => adj z.1 z.2 i)
  start : ∀ ρ i,adj 0 ρ i=D.curve ρ i

namespace Sample
variable (U : D.Sample)
def amount (s x : ℝ) (ρ : D.Id → ℝ) (i : D.Id) :=
  D.split s i*x+U.adj s ρ i
def value (s x : ℝ) (ρ : D.Id → ℝ) := avg ρ (U.amount s x ρ)
structure Winner (s x : ℝ) (ρ : D.Id → ℝ) : Prop where
  prob : Prob ρ
  below : ∀ i,U.value s x ρ ≤ U.amount s x ρ i

lemma Winner.touch {U : D.Sample} (h : U.Winner s x ρ) (hi : 0<ρ I) :
    U.value s x ρ=U.amount s x ρ I := (h.prob.at_min h.below I hi).symm
end Sample

lemma average_zero (h : Prob ρ) (hb : D.b₀ ρ=0) (hi : 0<ρ I) : D.weight I=0 := by
  rw [b₀,avg] at hb
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (h.pos i) (D.weight_mem i).1)).mp hb I (mem_univ _))).resolve_left hi.ne'

lemma average_one (h : Prob ρ) (hb : D.b₀ ρ=1) (hi : 0<ρ I) : D.weight I=1 := by
  have e : avg ρ (fun i => 1-D.weight i)=0 := by
    rw [avg_sub,h.const,←show D.b₀ ρ=avg ρ D.weight from rfl,hb,sub_self]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (h.pos i) (sub_nonneg.mpr (D.weight_mem i).2))).mp e I
      (mem_univ _))).resolve_left hi.ne')).symm

lemma idle (h : Prob ρ) (hb : D.b₀ ρ=0) : D.worked ρ := by
  have e : D.Pbar ρ=0 := h.same fun i hi => by rw [rel,average_zero h hb hi,zero_mul]
  rw [worked,threshold,hb,e,div_zero]
  linarith only [D.ep,D.zero_target]

lemma fixed (h : Prob ρ) (h₀ : ∀ i,0<ρ i → i=D.last) : D.worked ρ := by
  have e : D.Pbar ρ=0 := h.same fun i hi => by
    have h₁ : D.J D.last=0 := by rw [J,D.last_label];rfl
    rw [rel,addP,h₀ _ hi,D.zero_pt.1,h₁,mul_zero,add_zero,mul_zero]
  have hm : D.b₀ ρ=1 := h.same fun i hi => (h₀ _ hi) ▸ D.last_weight
  rw [worked,threshold,e,hm,D.one_target,div_one]
  linarith only [D.ep,mul_nonneg bp.le (sq_nonneg (D.Rbar ρ))]
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
