import Papers.CragWeights
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}

open Finset
namespace Deck
variable {D : Deck} {ρ : D.Id → ℝ}

def meanK (D : Deck) (ρ : D.Id → ℝ) := D.cost-avg ρ D.fee-avg ρ D.P-D.Rbar ρ^2/2
def variance (D : Deck) (ρ : D.Id → ℝ) := avg ρ (fun i => D.R₀ i ^2)-D.Rbar ρ^2

namespace AtBend
variable (h : AtBend ρ x)
include h
lemma value : D.b₀ ρ=1 := h.prob.same h.full
lemma rad_avg : avg ρ D.R₀=D.Rbar ρ := by
  refine h.prob.congr fun i hi => ?_
  rw [alt,h.full _ hi,one_mul]
lemma tag_price : avg ρ D.P=D.Pbar ρ := by
  refine h.prob.congr fun i hi => ?_
  have hw := h.full _ hi
  obtain ⟨u,rfl⟩ := D.wt_full hw
  rw [rel,addP,D.tip_idx,hw,mul_zero,add_zero,one_mul]
lemma arc_cost : avg ρ (D.motion ρ x)=
    D.cost-D.meanK ρ+D.Rbar ρ^2/2+x*D.clock ρ := by
  unfold motion
  rw [avg_add,avg_add,avg_add,avg_scale,avg_scale,h.rad_avg,meanK,clock]
  ring
lemma avg_k : avg ρ D.value=D.meanK ρ-D.variance ρ/2 := by
  change avg ρ (fun i => D.cost-D.fee i-D.P i-D.R₀ i ^2/2)=_
  rw [avg_sub,avg_sub,avg_sub,h.prob.const,avg_dvd,meanK,variance]
  ring

lemma square (u : ℝ) : avg ρ (fun i => (u-D.R₀ i)^2)=D.variance ρ+(u-D.Rbar ρ)^2 := by
  simp only [sub_sq,avg_add,avg_sub,avg_scale,h.prob.const,h.rad_avg,variance]
  ring

lemma var_nn : 0≤D.variance ρ := by
  have he := h.square (D.Rbar ρ)
  rw [sub_self,zero_pow (by norm_num : 2≠0),add_zero] at he
  rw [←he]
  exact h.prob.ge fun _ _ => sq_nonneg _

lemma lower (Y : D.Z) :
    D.S.k Y.val+(Mean.radius Y.val.pt-D.Rbar ρ)^2/2 ≤
    D.meanK ρ+x*(Y.val.time-D.clock ρ) := by
  have hm := h.minimum (D.tip Y) rfl
  rw [h.arc_cost,motion,D.tip_time,D.tip_radius] at hm
  have h₀ : D.S.k Y.val=D.cost-D.fee (D.tip Y)-D.P (D.tip Y)-Mean.radius Y.val.pt^2/2 :=
    (D.tip_val Y).symm
  rw [h₀]
  linarith only [hm]

lemma upper (Y : D.Z) :
    D.meanK ρ+(D.S.strength-1)*D.variance ρ/2+
      D.S.strength*(Mean.radius Y.val.pt-D.Rbar ρ)^2/2 ≤
    D.S.k Y.val+Y.val.slope*(D.clock ρ-Y.val.time) := by
  have hm : avg ρ (fun i => D.value i+D.S.strength*(Mean.radius Y.val.pt-D.R₀ i)^2/2) ≤
      avg ρ (fun i => D.S.k Y.val+Y.val.slope*(D.time i-Y.val.time)) := by
    refine h.prob.compare fun i hi => ?_
    obtain ⟨u,rfl⟩ := D.wt_full (h.full i hi)
    rw [D.tip_val,D.tip_radius,D.tip_time]
    exact D.chain.control _ Y.property _ u.property
  rw [avg_add,h.avg_k,avg_dvd,avg_scale,h.square,avg_add,h.prob.const,avg_scale,avg_sub,
    h.prob.const] at hm
  unfold clock
  linarith only [hm]
end AtBend
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
