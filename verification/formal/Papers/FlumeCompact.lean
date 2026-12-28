import Papers.FlumeSum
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

lemma gather {w : ℕ → D.Id → ℝ} (h : ∀ i,Prob (w i)) :
    ∃ ρ,Prob ρ ∧ Tendsto w net (𝓝 ρ) := by
  have hm : (↑((hyperfilter ℕ).map w) : Filter (D.Id → ℝ)) ≤ 𝓟 (stdSimplex ℝ D.Id) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact mem_map.mpr (Eventually.of_forall h)
  obtain ⟨x,hx,ht⟩ := (isCompact_stdSimplex ℝ D.Id).ultrafilter_le_nhds _ hm
  rw [Ultrafilter.coe_map] at ht
  exact ⟨x,hx,ht⟩

lemma avg_lim {ι : Type} [Fintype ι] (p : ι → ℝ) : Continuous (fun q => avg q p) := by
  unfold avg
  fun_prop

namespace Sample
variable {U : D.Sample} {s x : ℕ → ℝ} {w : ℕ → D.Id → ℝ}

def compact (hu : ∀ i,U.Winner (s i) (x i) (w i)) (hs : ∀ i,0< s i)
    (ht : Near (ofSeq s) 0) (hp : Prob ρ) (hw : Tendsto w net (𝓝 ρ)) : Station ρ where
  S := ofSeq s
  G := ofSeq x
  cost := ofSeq fun i => U.value (s i) (x i) (w i)
  adj j := ofSeq fun i => U.adj (s i) (w i) j
  sp := ofSeq_lt_ofSeq.mpr (Eventually.of_forall hs)
  near := ht
  prob := hp
  law j := by
    rw [←U.start,near_seq]
    exact (U.cont j).continuousAt.tendsto.comp ((near_seq.mp ht).prodMk_nhds hw)
  minor j := lift_le (u:=fun i => U.value (s i) (x i) (w i))
    (v:=fun i => U.amount (s i) (x i) (w i) j) (fun i => (hu i).below j)
  hit j hj := by
    have he : ∀ᶠ i in net,0<w i j := (tendsto_pi_nhds.mp hw j).eventually (lt_mem_nhds hj)
    exact Germ.coe_eq.mpr (show (fun i => U.value (s i) (x i) (w i)) =ᶠ[net]
      (fun i => U.amount (s i) (x i) (w i) j) from he.mono fun i hi => (hu i).touch hi)

def combined (U : D.Sample) (s x : ℝ) (w : D.Id → ℝ) :=
  M*(1-D.b₀ w)+s*D.clock w-s^2*U.value s x w

lemma check (hu : ∀ i,U.Winner (s i) (x i) (w i)) (hs : ∀ i,0< s i)
    (ht : Near (ofSeq s) 0) (hp : Prob ρ) (hw : Tendsto w net (𝓝 ρ))
    (hn : ∀ i,U.value (s i) (x i) (w i)≤0) (he : b<D.S.goal) :
    ∀ᶠ i in net, b*s i<U.combined (s i) (x i) (w i) := by
  let F := compact hu hs ht hp hw
  apply (ofSeq_lt_ofSeq (f:=fun i => b*s i) (g:=fun i => U.combined (s i) (x i) (w i))).mp
  by_contra! h
  have hr : Near (ofSeq (fun i => D.b₀ (w i))) (D.b₀ ρ) :=
    near_seq.mpr ((avg_lim D.weight).continuousAt.tendsto.comp hw)
  have hz : Near (ofSeq (fun i => D.clock (w i))) (D.clock ρ) :=
    near_seq.mpr ((avg_lim D.time).continuousAt.tendsto.comp hw)
  apply he.not_ge
  refine F.press hr hz ?_ ?_ ?_ ?_
  · exact lift_le (v:=fun _ => 1) fun i => (D.avg_weight (hu i).prob).2
  · exact lift_le (u:=fun _ => 0) fun i => (D.clock_mem (hu i).prob).1
  · exact lift_le (u:=fun i => U.value (s i) (x i) (w i)) (v:=fun _ => 0) hn
  rw [mul_comm F.S (b:ℝ*)]
  exact h
end Sample
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
