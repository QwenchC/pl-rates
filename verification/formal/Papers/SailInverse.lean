import Papers.SailGlue
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : Type*} [Finite J] {C : J → E → Prop}
  {x₀ : E} {F : E → E} {B : J → E → E} {D : E →L[ℝ] E}

/-- Germ of the inverse, together with the finitely many analytic extensions
and the active ordering tests for those extensions. -/
structure Solved (C : J → E → Prop) (F : E → E) (B : J → E → E)
    (x₀ : E) (G : E → E) (P : J → E → E) : Prop where
  origin : G (F x₀)=x₀
  smooth : ∃ D : E →L[ℝ] E, HasStrictFDerivAt G D (F x₀)
  left : ∀ᶠ x in 𝓝 x₀,G (F x)=x
  right : ∀ᶠ y in 𝓝 (F x₀),F (G y)=y
  extension : ∀ j,C j x₀ → P j (F x₀)=x₀ ∧ ContDiffAt ℝ ω (P j) (F x₀) ∧
    ∀ᶠ y in 𝓝 (F x₀),B j (P j y)=y
  agree : ∀ᶠ y in 𝓝 (F x₀),∀ j,C j (G y) → C j x₀ ∧ G y=P j y

variable [CompleteSpace E]
lemma extension {D : E ≃L[ℝ] E} (h : ContDiffAt ℝ ω F x₀)
    (g : HasFDerivAt F (D : E →L[ℝ] E) x₀) :
    ∃ L, L (F x₀)=x₀ ∧ ContDiffAt ℝ ω L (F x₀) ∧
       (∀ᶠ y in 𝓝 (F x₀),F (L y)=y) ∧ (∀ᶠ x in 𝓝 x₀,L (F x)=x) := by
  have hn : (ω : ℕ∞ω)≠0 := by simp
  have t := h.hasStrictFDerivAt' g hn
  exact ⟨h.localInverse g hn,h.localInverse_apply_image g hn,h.to_localInverse g hn,
    t.eventually_right_inverse,t.eventually_left_inverse⟩

lemma Selection.inverse (H : Selection C F B x₀)
    (e : E ≃L[ℝ] E)
    (hb : ∀ j,C j x₀ → ContDiffAt ℝ ω (B j) x₀ ∧ HasFDerivAt (B j) (e : E →L[ℝ] E) x₀) :
    ∃ G P,Solved C F B x₀ G P := by
  have h := H.strict (D:=(e : E →L[ℝ] E)) fun j hj =>
    (hb j hj).1.hasStrictFDerivAt' (hb j hj).2 (by simp)
  let G := h.localInverse F e x₀
  have hg : G (F x₀)=x₀ := h.localInverse_apply_image
  have ht : Tendsto G (𝓝 (F x₀)) (𝓝 x₀) := by
    have t : Tendsto G (𝓝 (F x₀)) (𝓝 (G (F x₀))) := h.to_localInverse.continuousAt.tendsto
    rwa [hg] at t
  have ep : ∀ j, ∃ L, C j x₀ → L (F x₀)=x₀ ∧ ContDiffAt ℝ ω L (F x₀) ∧
       (∀ᶠ y in 𝓝 (F x₀),B j (L y)=y) ∧ (∀ᶠ x in 𝓝 x₀,L (B j x)=x) := by
    intro j
    by_cases hj : C j x₀
    · have he := extension (hb j hj).1 (hb j hj).2
      rw [←H.coincides.self_of_nhds j hj] at he
      exact he.imp fun _ a _ => a
    exact ⟨id,fun u => (hj u).elim⟩
  choose P hP using ep
  refine ⟨G,P,hg,⟨_,h.to_localInverse⟩,h.eventually_left_inverse,h.eventually_right_inverse,
    fun j hj => ⟨(hP j hj).1,(hP j hj).2.1,(hP j hj).2.2.1⟩,?_⟩
  have H₁ : ∀ᶠ x in 𝓝 x₀,∀ j,C j x₀ → P j (B j x)=x := by
    rw [eventually_all]
    intro j
    by_cases hj : C j x₀
    · exact (hP j hj).2.2.2.mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hj h).elim
  have hr : ∀ᶠ y in 𝓝 (F x₀),F (G y)=y := h.eventually_right_inverse
  filter_upwards [ht.eventually H.closed.self_of_nhds,ht.eventually H.coincides,
    ht.eventually H₁,hr] with y hs hc he hy j hj
  have hx := hs j hj
  exact ⟨hx,by simpa only [←hc j hj,hy] using (he j hx).symm⟩

end PL01.Family.Coin.Fixed.Core.Saddle
