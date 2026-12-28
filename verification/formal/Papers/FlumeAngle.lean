import Papers.FlumeBounds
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

def qVal (D : Deck) (ρ : D.Id → ℝ) := -W*(D.Rbar ρ/D.b₀ ρ)
def rVal (D : Deck) (ρ : D.Id → ℝ) :=
  max 0 ((-(D.S.c*X*baseNorm (D.b₀ ρ))-D.reading ρ (D.qVal ρ) 0)/D.b₀ ρ)

lemma at_zero (D : Deck) (ρ : D.Id → ℝ) :
    D.reading ρ (D.qVal ρ) 0=D.headVal (D.b₀ ρ)-D.threshold ρ/a := by
  rw [reading,qVal,bill,threshold]
  by_cases hb : D.b₀ ρ=0
  · simp [hb]
  have hx : β=a*W/2 := by rw [β,aW]
  have := ap
  have := wp
  rw [hx]
  field_simp
  ring

lemma low (h : Prob ρ) :
    -(D.S.c*X*baseNorm (D.b₀ ρ))≤D.reading ρ (D.qVal ρ) (D.rVal ρ) := by
  rcases (D.avg_weight h).1.eq_or_lt with hb|hb
  · have ep : D.Pbar ρ=0 := h.same fun i hi => by rw [rel,average_zero h hb.symm hi,zero_mul]
    simp only [reading,bill,qVal,←hb,ep,zero_div,div_zero,mul_zero,zero_mul,sub_zero,add_zero]
    simpa only [←hb] using head_cost h
  have he := (div_le_iff₀' hb).mp (show
    (-(D.S.c*X*baseNorm (D.b₀ ρ))-D.reading ρ (D.qVal ρ) 0)/D.b₀ ρ≤D.rVal ρ from le_max_right _ _)
  rw [reading,bill] at he ⊢
  linarith only [he]

lemma high (h : Prob ρ) (ht : D.worked ρ) :
    D.reading ρ (D.qVal ρ) (D.rVal ρ)≤D.S.c*X*baseNorm (D.b₀ ρ)+D.ε/a := by
  have e : D.reading ρ (D.qVal ρ) 0≤D.S.c*X*baseNorm (D.b₀ ρ)+D.ε/a := by
    rw [at_zero,headVal]
    rw [worked,target] at ht
    unfold baseNorm
    apply le_of_mul_le_mul_left _ ap
    rw [mul_sub,mul_div_cancel₀ _ ap.ne',mul_add a _ (D.ε/a),mul_div_cancel₀ _ ap.ne']
    linarith only [ht]
  let t := (-(D.S.c*X*baseNorm (D.b₀ ρ))-D.reading ρ (D.qVal ρ) 0)/D.b₀ ρ
  rcases le_total t 0 with he|he
  · rwa [rVal,max_eq_left he]
  rw [rVal,max_eq_right he]
  rcases (D.avg_weight h).1.eq_or_lt with h₀|h₀
  · simpa only [t,←h₀,div_zero] using e
  have hv : D.reading ρ (D.qVal ρ) t= -(D.S.c*X*baseNorm (D.b₀ ρ)) := by
    rw [show D.reading ρ (D.qVal ρ) t=D.reading ρ (D.qVal ρ) 0+D.b₀ ρ*t by
      simp only [reading,bill];ring]
    unfold t
    rw [mul_div_cancel₀ _ h₀.ne',add_sub_cancel]
  change D.reading ρ (D.qVal ρ) t≤_
  rw [hv]
  have := D.S.cp
  have := D.ep
  have := ap
  have := xp
  have hn : 0≤D.S.c*X*baseNorm (D.b₀ ρ) := by unfold baseNorm;positivity
  exact (neg_nonpos.mpr hn).trans (by positivity)
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
