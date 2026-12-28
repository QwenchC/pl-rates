import Papers.SailLeg
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}

omit [NormedSpace ℝ E] in
lemma tube {P : E → ℝ → Prop} {X : E → ℝ} (hx : ContinuousAt X x₀)
    (hr : ∀ r, ∀ᶠ u in 𝓝 (x₀,r), P u.1 u.2) :
    ∀ᶠ x in 𝓝 x₀, ∀ r∈Icc (0:ℝ) (X x), P x r := by
  let F := {u : E × ℝ | P u.1 u.2}
  have hs : ({x₀} : Set E) ×ˢ Icc 0 (X x₀+1) ⊆ _root_.interior F := by
    rintro ⟨x,r⟩ ⟨he,_⟩
    change x=x₀ at he
    subst x
    exact mem_interior_iff_mem_nhds.mpr (hr r)
  obtain ⟨U,V,oU,_,hu,hv,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hs
  filter_upwards [oU.mem_nhds (hu (mem_singleton x₀)),
    hx.eventually (gt_mem_nhds (show X x₀<X x₀+1 by linarith))] with x ux sx
  intro r rx
  have hh : (x,r) ∈ U ×ˢ V := ⟨ux,hv ⟨rx.1,rx.2.trans (mem_Iio.mp sx).le⟩⟩
  exact (show (x,r) ∈ F from interior_subset (h hh))

lemma wave_tube {D F X B : E → ℝ} (hd : ContDiffAt ℝ ω D x₀)
    (hf : ContDiffAt ℝ ω F x₀) (hb : ContDiffAt ℝ ω B x₀)
    (hx : ContDiffAt ℝ ω X x₀) (hz : D x₀=0) :
    ∀ᶠ e in 𝓝 x₀, ∀ x∈Icc (0:ℝ) (X e), 0<C (D e*F e) x ∧
      0≤S (D e*F e) x ∧ 0<rot (D e) (F e) 1 (B e) x := by
  have ev : ∀ᶠ e in 𝓝 x₀, ∀ x∈Icc (0:ℝ) (X e), 0<C (D e*F e) x ∧
      0< sinc (D e*F e*x) ∧ 0<rot (D e) (F e) 1 (B e) x := by
    apply tube hx.continuousAt
    intro r
    have p : ContDiffAt ℝ ω (@Prod.fst E ℝ) (x₀,r) := by fun_prop
    have q : ContDiffAt ℝ ω (@Prod.snd E ℝ) (x₀,r) := by fun_prop
    have d := hd.comp (x₀,r) p
    have f := hf.comp (x₀,r) p
    have b := hb.comp (x₀,r) p
    have c := (C_cda (d.mul f) q).continuousAt
    have s := (sinc_cda ((d.mul f).mul q)).continuousAt
    have a := (rot_cda d f (contDiffAt_const (c:=(1:ℝ))) b q).continuousAt
    exact (c.eventually (lt_mem_nhds (by simp [hz]))).and
      ((s.eventually (lt_mem_nhds (by simp [hz]))).and (a.eventually (lt_mem_nhds (by simp [hz]))))
  filter_upwards [ev] with e he x hx
  obtain ⟨c,s,a⟩ := he x hx
  exact ⟨c,mul_nonneg hx.1 s.le,a⟩

end PL01.Family.Coin.Fixed.Core.Saddle
