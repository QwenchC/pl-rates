import Papers.FlumeCompact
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

namespace Sample
variable {U : D.Sample}

lemma along {w : ℕ → D.Id → ℝ} {s x : ℕ → ℝ} (hu : ∀ i,U.Winner (s i) (x i) (w i))
    (hs : ∀ i,0< s i) (ht : Tendsto s atTop (𝓝 0))
    {P : ℝ → ℝ → (D.Id → ℝ) → Prop}
    (h : ∀ ρ,Prob ρ → D.worked ρ → Tendsto w net (𝓝 ρ) → ∀ᶠ i in net,P (s i) (x i) (w i)) :
    ∀ᶠ i in net,P (s i) (x i) (w i) := by
  obtain ⟨ρ,hp,hw⟩ := gather (fun i => (hu i).prob)
  exact h ρ hp (compact hu hs (at_net ht) hp hw).guard hw

theorem uniform (U : D.Sample) (hb : b<D.S.goal)
    {P : ℝ → (D.Id → ℝ) → Prop}
    (h : ∀ ρ,Prob ρ → D.worked ρ → ∀ᶠ z in 𝓝 ((0:ℝ),ρ),P z.1 z.2) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ x ρ,U.Winner s x ρ → U.value s x ρ≤0 →
      P s ρ ∧ b*s<U.combined s x ρ := by
  by_contra hf
  have bad (n : ℕ) : ∃ s∈Ioo (0:ℝ) (1/(n+1:ℝ)),∃ x ρ, U.Winner s x ρ ∧
      U.value s x ρ≤0 ∧ ¬(P s ρ ∧ b*s<U.combined s x ρ) := by
    have he := (show ∃ᶠ s in 𝓝[>] (0:ℝ),¬(∀ x ρ,U.Winner s x ρ → U.value s x ρ≤0 →
      P s ρ ∧ b*s<U.combined s x ρ) by simpa using hf)
      |>.and_eventually (Ioo_mem_nhdsGT (show 0<1/(n+1:ℝ) by positivity))
    obtain ⟨s,hh,hs⟩ := he.exists
    push Not at hh
    exact ⟨s,hs,by simpa [not_and] using hh⟩
  choose s hs x w hw hn hu using bad
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (hs i).1.le) (fun i => (hs i).2.le)
  have hp := fun i => (hs i).1
  obtain ⟨ρ,hρ,hv⟩ := gather (fun i => (hw i).prob)
  have hd := compact hw hp (at_net ht) hρ hv
  have he := ((ht.mono_left net_le).prodMk_nhds hv).eventually (h ρ hρ hd.guard)
  obtain ⟨i,hi⟩ := (he.and (check hw hp (at_net ht) hρ hv hn hb)).exists
  exact hu i hi
end Sample
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
