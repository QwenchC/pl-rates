import Papers.SailChord
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {J : Type*} [Finite J] {C : J → E → Prop}
  {x₀ : E} {F : E → G} {B : J → E → G} {D : E →L[ℝ] G}

/-- A finite choice of smooth formulas has a strict derivative wherever all
applicable formulas agree to first order. The tests are closed locally. -/
structure Selection (C : J → E → Prop) (F : E → G) (B : J → E → G) (x₀ : E) : Prop where
  covers : ∀ x, ∃ j, C j x
  closed : ∀ᶠ x in 𝓝 x₀, ∀ᶠ y in 𝓝 x,∀ j,C j y → C j x
  coincides : ∀ᶠ x in 𝓝 x₀,∀ j,C j x → F x=B j x

lemma Selection.strict (H : Selection C F B x₀)
    (h : ∀ j,C j x₀ → HasStrictFDerivAt (B j) D x₀) : HasStrictFDerivAt F D x₀ := by
  rw [hasStrictFDerivAt_iff_isLittleO,isLittleO_iff]
  intro ε hε
  have he : ∀ᶠ p : E × E in 𝓝 (x₀,x₀),∀ j,C j x₀ →
      ‖B j p.1-B j p.2-D (p.1-p.2)‖≤ε*‖p.1-p.2‖ := by
    rw [eventually_all]
    intro j
    by_cases hj : C j x₀
    · exact ((h j hj).isLittleO.def hε).mono fun _ hn _ => hn
    exact Eventually.of_forall fun _ e => (hj e).elim
  rw [nhds_prod_eq] at he
  obtain ⟨u,hu,v,hv,pair⟩ := Filter.mem_prod_iff.mp he
  have main := H.closed.and (H.coincides.and H.closed.self_of_nhds)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hu hv) main)
  let G₀ := fun x => F x-D x
  have est (a) (ha : a∈ball x₀ r) : ∀ᶠ b in 𝓝 a, ‖G₀ b-G₀ a‖≤ε*‖b-a‖ := by
    filter_upwards [isOpen_ball.mem_nhds ha,(sub ha).2.1] with b hb hh
    obtain ⟨j,hj⟩ := H.covers b
    have h' := hh j hj
    have h'' := (sub ha).2.2.2 j h'
    have e : G₀ b-G₀ a=B j b-B j a-D (b-a) := by
      rw [map_sub,(sub hb).2.2.1 _ hj |>.symm,(sub ha).2.2.1 _ h' |>.symm]
      unfold G₀
      abel
    rw [e]
    exact pair (show (b,a)∈u ×ˢ v from ⟨(sub hb).1.1,(sub ha).1.2⟩) j h''
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (ball_mem_nhds x₀ hr) (ball_mem_nhds x₀ hr)] with p hp
  have e : F p.1-F p.2-D (p.1-p.2)=G₀ p.1-G₀ p.2 := by
    rw [map_sub];unfold G₀;abel
  rw [e]
  exact chord (convex_ball _ _) est hp.2 hp.1

end PL01.Family.Coin.Fixed.Core.Saddle
