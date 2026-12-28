import Papers.CompactFrame
/-! Closedness of a piece modulo collapse to a point. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open Arcs (Chain pick ultralimit)
open scoped Classical
variable {F : Ultrafilter ℝ} {D : ℝ → ℝ → E} {A : E × ℝ} {S R : ℝ → ℝ}
variable [FiniteDimensional ℝ E]
namespace Closing
variable (C : Closing P F D X)
include C


omit [Fintype ι] in
lemma line (w : Window P.T F S R)
    (hs : Tendsto S F (𝓝 s)) (ht : Tendsto R F (𝓝 t))
    (h : ∀ᶠ r in (F:Filter ℝ), StepLine (D r) (S r) (R r)) : StepLine X s t := by
  unfold StepLine at h
  obtain ⟨V,hv⟩ := pick h
  obtain ⟨x,hx,he⟩ := fixed_unit (hv.mono fun _ e => e.1)
  refine ⟨x,he,?_⟩
  intro u hu
  obtain ⟨B,hb,hi,hz⟩ := C.at_time w hs ht hu
  exact tendsto_nhds_unique (hz.sub (C.moving w.start hs)) (((hb.sub hs).smul hx).congr'
    ((hv.and hi).mono fun _ e => (e.1.2 _ e.2).symm))

omit [Fintype ι] in
lemma arc (w : Window P.T F S R)
    (hs : Tendsto S F (𝓝 s)) (ht : Tendsto R F (𝓝 t)) (hp : 0 < t)
    (h : ∀ᶠ r in (F:Filter ℝ), StepArc P (D r) (P.dial A r) (S r) (R r)) :
    StepArc P X (P.dial A 0) s t := by
  have hc : Continuous (P.dial A) := by unfold Arena.dial;fun_prop
  have hd : Tendsto (P.dial A) F (𝓝 (P.dial A 0)) := (hc.tendsto _).comp C.vanishes
  have hb := le_of_tendsto_of_tendsto ((ht.pow 2).const_mul (P.a*(P.a-P.l))) hd
    (h.mono fun _ e => e.2.1)
  have hpos := (mul_pos (mul_pos (P.hl.trans_lt P.ha) (sub_pos.mpr P.ha)) (pow_pos hp 2)).trans_le hb
  obtain ⟨U,hu⟩ := pick (h.mono fun _ e => e.2.2)
  obtain ⟨V,hv⟩ := pick hu
  obtain ⟨x,y,hx,hy,ho⟩ := fixed_frame (hv.mono fun _ e => e.1)
  refine ⟨hpos,hb,x,y,ho,?_⟩
  intro u hi
  obtain ⟨B,hB,he,hz⟩ := C.at_time w hs ht hi
  exact tendsto_nhds_unique (hz.sub (C.moving w.start hs))
    (((stroke_limit _ _ hpos hd hx hy hB).sub (stroke_limit _ _ hpos hd hx hy hs)).congr'
      ((hv.and he).mono fun _ e => (e.1.2 _ e.2).symm))

lemma piece (w : Window P.T F S R)
    (hs : Tendsto S F (𝓝 s)) (ht : Tendsto R F (𝓝 t))
    (h : ∀ᶠ r in (F:Filter ℝ), Piece P (D r) r (S r) (R r)) : Piece P X 0 s t := by
  by_cases e : s=t
  · exact .inl e
  have hst := (le_of_tendsto_of_tendsto hs ht (w.mono fun _ e => e.2.1)).lt_of_ne e
  have hp := (ge_of_tendsto hs (w.mono fun _ e => e.1)).trans_lt hst
  unfold Piece at h
  rcases Ultrafilter.eventually_or.mp h with hh|hh
  · exact .inl (tendsto_nhds_unique hs (ht.congr' (hh.mono fun _ e => e.symm)))
  rcases Ultrafilter.eventually_or.mp hh with hl|ha
  · exact .inr (.inl (C.line w hs ht hl))
  have h' : ∀ᶠ r in (F:Filter ℝ), ∃ A : P.faces, StepArc P (D r) (P.dial A r) (S r) (R r) :=
    ha.mono fun _ ⟨A,hA,H⟩ => ⟨⟨A,hA⟩,H⟩
  obtain ⟨A,hA⟩ := Ultrafilter.eventually_exists_iff.mp h'
  exact .inr (.inr ⟨A,A.property,C.arc w hs ht hp hA⟩)

end Closing

end PL01.Family.Interp.Billiard
