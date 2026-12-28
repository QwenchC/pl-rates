import Papers.BasilRange
import Papers.WashSharp
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval.Uniform
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Trails
variable {q : Plan} {j : Jet} {a K η p : ℝ}

open Table
lemma prescribed (hp : 0 < p) (hl : p ≤ 1/1000000) :
    0 < count p ∧ bound (sample p) 0 ≤ rate p ∧
      bound (sample p) (mesh (sample p) (count p)) ≤ rate p := by
  obtain ⟨g,hc,hs,_⟩ := size hp hl
  have ht := g.ready.t
  have hn : 0 < count p := Nat.ceil_pos.mpr (one_div_pos.mpr ht)
  exact ⟨hn,compare g.ready hc hs (pow_nonneg ht.le 3),
    compare g.ready hc hs (hc.cells g.ready hn (Nat.le_ceil _))⟩

lemma accurate : Accurate rate C₃ := by
  have he := (Asymptotics.isBigO_refl (fun p : ℝ => p^2)
    (𝓝[>] (0:ℝ))).const_mul_left excess
  have hh := Arc.upper_curve
  unfold Accurate at *
  apply (hh.add he).congr' _ (EventuallyEq.refl _ _)
  filter_upwards [bands] with p hp
  have ht : Arc.ceil₃ p=(sample p).value := hp.computed.symm
  simp only [rate,ht]
  ring

theorem at_parameter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hp : 0 < p) (hl : p ≤ 1/1000000) (F : Smooth E) (hf : ConvexPL p F) (h₀ : F.f 0=1) :
    continuousLoss (sample p) F ≤ rate p ∧
    finiteLoss (sample p) F (count p) ≤ rate p := by
  obtain ⟨hn,hc,hm⟩ := prescribed hp hl
  obtain ⟨v,_,_,he⟩ := size hp hl
  exact ⟨(v.uniform he hf h₀).trans hc,(v.midpoints he hf h₀ hn).trans hm⟩

theorem seeds (hp : 0 < p) (hl : p ≤ 1/1000000) :
    Trails.Arc.Shield.full p ≤ Trails.Arc.Shield.atoms p (count p+2) ∧
    Trails.Arc.Shield.atoms p (count p+2) ≤ rate p := by
  obtain ⟨hn,_,hm⟩ := prescribed hp hl
  obtain ⟨v,_,_,he⟩ := size hp hl
  exact ⟨Trails.Arc.Shield.unrestricted p (by omega),(v.finite_game he hn).trans hm⟩

theorem seed_rate : Accurate (fun p => Trails.Arc.Shield.atoms p (count p+2)) C₃ := by
  apply Trails.Arc.Shield.full_sharp.squeeze accurate
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num :
    (0:ℝ) < 1/1000000)).filter_mono nhdsWithin_le_nhds] with p hp hl
  exact seeds hp hl.le

end PL01.Family.Coin.Seeds.Interval.Uniform
