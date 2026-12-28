import Papers.FlumeCorner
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

namespace Station
variable (F : Station ρ)

lemma scaled (hi : 0<ρ I) :
    -F.S*F.cost=F.factor I*M*F.tilt-F.S*F.adj I := by
  have hm : (M:ℝ*)≠0 := (Hyperreal.coe_pos.mpr mp).ne'
  rw [F.hit _ hi,tilt,factor]
  field_simp
  ring

lemma limit (hb : D.b₀ ρ=1) (h : -F.S*F.cost≤(x:ℝ*)) : Lim F.tilt := by
  obtain ⟨i,hi⟩ := F.prob.find
  have ha := F.factor_near i
  rw [average_one F.prob hb hi] at ha
  have he := (ha.mul (const M)).reval (one_mul _)
  obtain ⟨Y,hy,h₁⟩ := F.floor hb
  refine hy.lim.between ((((const x).plus ((F.law i).lim.small F.near)).div he mp.ne').lim) h₁ ?_
  rw [le_div_iff₀' (he.pos mp)]
  rw [F.scaled hi] at h
  exact sub_le_iff_le_add.mp h

lemma bounded (hb : D.b₀ ρ=1) (h : -F.S*F.cost≤(x:ℝ*)) :
    Near (-F.S*F.cost) (M*st F.tilt) := by
  obtain ⟨i,hi⟩ := F.prob.find
  have ha := F.factor_near i
  rw [average_one F.prob hb hi] at ha
  rw [F.scaled hi]
  exact (((ha.mul (const M)).reval (one_mul _)).mul (F.limit hb h).near).minus
    ((F.law i).lim.small F.near)

include F in
lemma press {b₀ C : ℝ*} (hr : Near b₀ (D.b₀ ρ)) (hs : Near C (D.clock ρ))
    (hu : b₀≤1) (hn : 0≤C) (hm : F.cost≤0)
    (h : (M:ℝ*)*(1-b₀)+F.S*C-F.S^2*F.cost≤F.S*x) :
    D.S.goal≤x := by
  have hp := F.sp
  have hl : 0≤(M:ℝ*)*(1-b₀) :=
    mul_nonneg (Hyperreal.coe_pos.mpr mp).le (sub_nonneg.mpr hu)
  have hb : D.b₀ ρ=1 := by
    have h₁ := ((const M).mul (one.sub hr)).le ((const x).lim.small F.near) (by
      linarith only [h,mul_nonneg hp.le hn,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg F.S) hm])
    exact (D.avg_weight F.prob).2.antisymm (by
      have := nonpos_of_mul_nonpos_right h₁ mp
      linarith)
  have he : -F.S*F.cost+C≤(x:ℝ*) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hl,h]
  have ht := (le_add_of_nonneg_right hn).trans he
  have h₁ := ((F.bounded hb ht).add hs).le (const x) he
  linarith only [h₁,(F.at_bend hb (F.limit hb ht)).bracket.1]
end Station
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
