import Papers.KeelValue
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : Type*} [Finite J] {C : J → E → Prop}
  {x₀ : E} {F : E → E} {B : J → E → E} {D : E →L[ℝ] E}

variable {Q : E → E} {R : J → E → E}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma selection_cont {f : E → G} {g : J → E → G}
    (H : Selection C f g x₀) (h : ∀ i,C i x₀ → ContDiffAt ℝ ω (g i) x₀) :
    ∀ᶠ x in 𝓝 x₀,ContinuousAt f x := by
  have he : ∀ᶠ x in 𝓝 x₀,∀ j,C j x₀ → ContinuousAt (g j) x := by
    simp only [eventually_all]
    exact fun j hj => (h j hj).analyticAt.eventually_continuousAt
  filter_upwards [he,H.closed,H.closed.self_of_nhds,H.coincides,
    eventually_eventually_nhds.mpr H.coincides] with x hx hc hc₀ hs hsg
  intro s hsn
  have h₁ : ∀ᶠ y in 𝓝 x,∀ j,C j x → g j y∈s := by
    simp only [eventually_all]
    intro j hj
    exact hx j (hc₀ j hj) (by rwa [← hs j hj])
  change ∀ᶠ y in 𝓝 x,f y∈s
  filter_upwards [hc,hsg,h₁] with y hy hfy gy
  obtain ⟨j,hj⟩ := H.covers y
  rw [hfy j hj]
  exact gy j (hy j hj)

lemma inverse_cont (H : Selection C F B x₀) (K : Solved C F B x₀ Q R) :
    ∀ᶠ y in 𝓝 (F x₀),ContinuousAt Q y := by
  have he : ∀ᶠ y in 𝓝 (F x₀), ∀ i,C i x₀ →
      ContinuousAt (R i) y ∧ B i (R i y)=y ∧ Q (F (R i y))=R i y ∧
      (∀ j,C j (R i y) → F (R i y)=B j (R i y)) ∧
      ∀ᶠ x in 𝓝 (R i y),∀ j,C j x → C j (R i y) := by
    rw [eventually_all]
    intro i
    by_cases hi : C i x₀
    · obtain ⟨hv,hc,hn⟩ := K.extension i hi
      have ht : Tendsto (R i) (𝓝 (F x₀)) (𝓝 x₀) := by
        have h₀ := hc.continuousAt.tendsto
        rwa [hv] at h₀
      filter_upwards [hc.analyticAt.eventually_continuousAt,hn,
        ht.eventually K.left,ht.eventually H.coincides,ht.eventually H.closed] with y a b c d e _
      exact ⟨a,b,c,d,e⟩
    exact Eventually.of_forall fun _ h => (hi h).elim
  filter_upwards [he,eventually_eventually_nhds.mpr K.agree] with y hy ha
  intro s hs
  have h₁ : ∀ᶠ z in 𝓝 y,∀ i,C i x₀ → C i (R i z) → R i z∈s := by
    rw [eventually_all]
    intro i
    by_cases hi : C i x₀
    · obtain ⟨h₀,hb,hc,hd,hL⟩ := hy i hi
      by_cases hj : C i (R i y)
      · rw [hd i hj,hb] at hc
        have hu : ∀ᶠ z in 𝓝 y,R i z∈s := h₀ (by rwa [←hc])
        exact hu.mono fun _ hz _ _ => hz
      filter_upwards [h₀.tendsto.eventually hL] with z h _ h'
      exact (hj (h _ h')).elim
    exact Eventually.of_forall fun _ h => (hi h).elim
  change ∀ᶠ z in 𝓝 y,Q z∈s
  filter_upwards [ha,h₁] with z hz h
  obtain ⟨i,hi⟩ := H.covers (Q z)
  obtain ⟨ha,hb⟩ := hz _ hi
  rw [hb] at hi ⊢
  exact h i ha hi

end PL01.Family.Coin.Fixed.Core.Star
