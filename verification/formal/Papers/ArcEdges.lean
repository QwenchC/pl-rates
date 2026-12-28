import Papers.ArcFormula
/-! The square root may vanish at the terminal time. Differentiate on the
interior, then use the continuous velocity to recover one-sided derivatives. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory
open Anchor (bar)
variable {d : ℝ}

lemma to_edges (hst : s < t) (hc : Continuous X) (hv : Continuous Y)
    (h : ∀ r ∈ Ioo s t, HasDerivAt X (Y r) r) :
    ∀ r ∈ Icc s t, HasDerivWithinAt X (Y r) (Icc s t) r := by
  have h' : DifferentiableOn ℝ X (Ioo s t) :=
    fun _ e => (h _ e).differentiableAt.differentiableWithinAt
  intro r hr
  rcases hr.1.eq_or_lt with e|e
  · subst r
    have hi := Ioo_mem_nhdsGT hst
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv h' hc.continuousWithinAt hi
      ((hv.continuousWithinAt (s:=Ioi s) (x:=s)).tendsto.congr'
        ((show ∀ᶠ u in 𝓝[>] s, u ∈ Ioo s t from hi).mono fun _ z => (h _ z).deriv.symm))).mono Icc_subset_Ici_self
  rcases hr.2.eq_or_lt with rfl|f
  · have hi := Ioo_mem_nhdsLT hst
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv h' hc.continuousWithinAt hi
      ((hv.continuousWithinAt (s:=Iio r) (x:=r)).tendsto.congr'
        ((show ∀ᶠ u in 𝓝[<] r, u ∈ Ioo s r from hi).mono fun _ z => (h _ z).deriv.symm))).mono Icc_subset_Iic_self
  exact (h _ ⟨e,f⟩).hasDerivWithinAt

omit [Fintype ι] in
lemma StepArc.speed (h : StepArc P X d s t) (hs : 0 ≤ s) (hst : s < t) :
    ∃ x y : E, Ortho x y ∧ ∀ r ∈ Icc s t,
      HasDerivWithinAt X (velocity P.a P.l d x y r) (Icc s t) r ∧ ‖velocity P.a P.l d x y r‖=1 := by
  obtain ⟨_,hd,x,y,ho,hf⟩ := h
  have hv : Continuous (velocity P.a P.l d x y) := by
    unfold velocity two spin Anchor.gain Anchor.theta;fun_prop
  have hp (u) (hu : u ∈ Ioo s t) : Interior P.a P.l d u := by
    have h0 := hs.trans_lt hu.1
    exact ⟨P.hl,P.ha,h0,(mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hu.2 h0.le (by decide : 2≠0))
      (mul_pos (P.hl.trans_lt P.ha) (sub_pos.mpr P.ha))).trans_le hd⟩
  have he := to_edges hst (stroke_cont _ _ _ x y) hv (fun _ h => d_stroke (hp _ h) x y)
  have ha (u) (hu : u ∈ Icc s t) :
      X u=stroke P.a P.l d x y u-stroke P.a P.l d x y s+X s := sub_eq_iff_eq_add.mp (hf _ hu)
  refine ⟨x,y,ho,fun r hr => ⟨?_,velocity_unit ho _ _ _ _⟩⟩
  exact (((he r hr).sub_const _).add_const (X s)).congr ha (ha _ hr)

end PL01.Family.Interp.Billiard
