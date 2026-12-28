import Papers.FlintMixture
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}
universe u₁
open Steps

/-- A single unbiased bit chooses a fixed table before any gradient is seen.
The same two tables work in every Hilbert space in the specified universe. -/
theorem fair_bit (hn : 2≤N) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ μ in 𝓝[>] (0:ℝ),∃ A : Fin 2 → Table,
      Guaranty.{u₁} μ N 2 A (fun _ => 1/2) (detValue μ N-c*μ^4) ∧
      Wm μ N 2≤detValue μ N-c*μ^4 := by
  let i : Ix N := ⟨N/2,by omega⟩
  let j : Ix N := ⟨N/2+1,by omega⟩
  have hi : 0< i.val := by change 0<N/2;omega
  obtain ⟨K⟩ := couple hn (Steps.middle hn)
  obtain ⟨T⟩ := end_arc K
  obtain ⟨L,hL,h⟩ := select (p:=i) (q:=j) T rfl
  obtain ⟨t,R⟩ := choose_tune N L
  refine ⟨reward t L,reward_pos R.tp hL,?_⟩
  filter_upwards [Steps.scale_event (h.and (Star.Play.fixed_budget K)),self_mem_nhdsWithin]
    with μ hm hp
  obtain ⟨δ,⟨W,hv,_⟩,hd,_,he,_,hx,_⟩ := hm
  have hu : detValue μ N=K.value δ := by rwa [he]
  rw [hu]
  refine ⟨tables (p:=i) K j δ t,mixture W hi R hp he (sub_nonneg.mp hx),?_⟩
  have hy : K.value δ-reward t L*μ^4∈values μ N 2 :=
    ⟨_,_,mixture.{0} W hi R hp he (sub_nonneg.mp hx)⟩
  exact csInf_le ⟨_,fun _ hz => universal (by omega) hd he hz⟩ hy

end PL01.Family.Coin.Fixed.Core.Star.Fair
