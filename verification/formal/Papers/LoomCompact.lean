import Papers.LoomWind
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

lemma uniform {E G : Type*} [TopologicalSpace E] [TopologicalSpace G] {x : E}
    {J : Set G} {P : E → G → Prop} (hc : IsCompact J)
    (h : ∀ y∈J, ∀ᶠ z in 𝓝 (x,y), P z.1 z.2) : ∀ᶠ e in 𝓝 x,∀ y∈J,P e y := by
  let S := {z : E × G | P z.1 z.2}
  have h₁ : ({x} : Set E) ×ˢ J ⊆ _root_.interior S := by
    rintro ⟨a,y⟩ ⟨he,hy⟩
    change a=x at he
    subst a
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨U,W,oU,_,hu,hw,H⟩ :=
    generalized_tube_lemma isCompact_singleton hc isOpen_interior h₁
  filter_upwards [oU.mem_nhds (hu (mem_singleton x))] with e he y hy
  exact (show (e,y)∈S from interior_subset (H ⟨he,hw hy⟩))

def globe (N : ℕ) := {Z : Mat N | triangular Z ∧ ‖Z‖=1}

lemma compact_globe (N : ℕ) : IsCompact (globe N) := by
  have he : {Z : Mat N | triangular Z} =
      ⋂ i : Ix N,⋂ j : Ix N, {Z : Mat N | ¬ (j< i ∧ i.val<N) → Z i j=0} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,triangular]
    exact ⟨fun h i j u => Classical.byContradiction fun e => u (h i j e),
      fun h i j e => Classical.byContradiction fun u => e (h i j u)⟩
  have hc : IsClosed {Z : Mat N | triangular Z} := by
    rw [he]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    by_cases h : j< i ∧ i.val<N
    · simp [h]
    simp only [h,not_false_eq_true,true_implies]
    exact isClosed_eq (by fun_prop) continuous_const
  have hs : globe N={Z : Mat N | triangular Z} ∩ sphere (0 : Mat N) 1 := by
    ext z
    simp [globe]
  rw [hs]
  exact (isCompact_sphere _ _).inter_left hc

end PL01.Family.Coin.Fixed.Core.Star
