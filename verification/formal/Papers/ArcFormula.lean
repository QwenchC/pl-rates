import Papers.LabelGuard
/-! Eliminate the path variable, leaving finite-dimensional parameters and scalar time tests. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open Arcs (Chain)
variable {k m n : ℕ}
namespace Test
omit [Fintype ι]


lemma necessary (h : P.Route X 0) (h0 : 0 ≤ s) (he : t ≤ P.T) (hc : Chain (Motion P X) k s t) :
    Form P k s t (X s) (X t) := by
  induction k generalizing s t with
  | zero =>
    change s=t at hc;subst t
    exact ⟨rfl,(from_route h h0 he).point⟩
  | succ k ih =>
    rw [Chain] at hc
    rw [Form]
    rcases hc with rfl|⟨u,v,h1,h2,h3,hl,hp,hr⟩
    · exact .inl ⟨rfl,(from_route h h0 he).point⟩
    refine .inr ⟨u,v,X u,X v,h1,h2,h3,ih h0 (h2.trans (h3.trans he)) hl,?_,
      ih ((h0.trans h1).trans h2) he hr⟩
    have H := from_route h (h0.trans h1) (h3.trans he)
    rcases hp with e|e|⟨d,hd,hb,e,f,ho,hf⟩
    · exact .inl (H.straight h2 (.inl e))
    · exact .inl (H.straight h2 (.inr e))
    refine .inr ⟨d,hd,hb,e,f,ho,H.other h2 ?_⟩
    intro q hq
    rw [bent,← hf q hq,add_sub_cancel]

lemma from_plan (h : P.Route X 0) (hp : Plan P X k) : Formula P k := by
  obtain ⟨p,t,ha,hb,hc,hw,hs,hf⟩ := hp
  have he := hw _ (right_mem_Icc.mpr ha)
  have h1 := from_route h (le_refl 0) (hb.trans hc)
  rw [h.1,he] at h1
  have h2 := (from_route h ha hc).straight hb hs
  rw [he] at h2
  have h3 := necessary h (ha.trans hb) le_rfl hf
  rw [h.2.1] at h3
  exact ⟨p,t,X t,ha,hb,hc,h1.other ha (fun _ h => (hw _ h).symm),h2,h3⟩

lemma Trip.then_trip (h1 : Trip P s r x y) (h2 : Trip P r t y z)
    (h : s ≤ r) (g : r ≤ t) : Trip P s t x z := by
  obtain ⟨A,ha⟩ := h1
  obtain ⟨B,hb⟩ := h2
  let X (q : ℝ) := if q ≤ r then A q else B q
  have hA : EqOn X A (Icc s r) := fun _ h => ite_eq_left h.2
  have hB : EqOn X B (Icc r t) := by
    intro q hq
    rcases hq.1.eq_or_lt with e|e
    · subst q;exact (hA (right_mem_Icc.mpr h)).trans (ha.2.1.trans hb.1.symm)
    exact ite_eq_right e.not_ge
  have hl := ha.other h hA
  have hr := hb.other g hB
  refine ⟨X,hl.1,hr.2.1,?_,?_⟩
  · intro i q hq
    rcases le_total q r with e|e
    · exact hl.2.2.1 i q ⟨hq.1,e⟩
    exact hr.2.2.1 i q ⟨e,hq.2⟩
  intro u v hu huv hv
  rcases le_total v r with e|e
  · exact hl.2.2.2 u v hu huv e
  rcases le_total r u with f|f
  · exact hr.2.2.2 u v f huv hv
  apply (norm_sub_le_norm_sub_add_norm_sub _ (X r) _).trans
  linarith [hl.2.2.2 u r hu f le_rfl,hr.2.2.2 r v le_rfl e hv]

lemma Straight.trip (h : Straight P s t x y) : Trip P s t x y := by
  rcases h with e|⟨_,_,f⟩
  · exact ⟨_,e.2⟩
  exact ⟨_,f⟩

lemma sufficient (hf : Form P k s t x y) : Trip P s t x y := by
  induction k generalizing s t x y with
  | zero => rw [Form] at hf;exact ⟨_,hf.2⟩
  | succ k ih =>
    rw [Form] at hf
    rcases hf with h|⟨u,v,a,b,h1,h2,h3,hl,hp,hr⟩
    · exact ⟨_,h.2⟩
    have H : Trip P u v a b := by
      rcases hp with h|⟨_,_,_,_,_,_,he⟩
      · exact h.trip
      exact ⟨_,he⟩
    exact ((ih hl).then_trip H h1 h2).then_trip (ih hr) (h1.trans h2) h3

lemma realize (h : Formula P k) : ∃ X, P.Route X 0 := by
  obtain ⟨p,t,y,ha,hb,hc,hw,hs,hf⟩ := h
  have H : Trip P 0 p P.x P.x := ⟨_,hw⟩
  obtain ⟨X,h1,h2,h3,h4⟩ := (H.then_trip hs.trip ha hb).then_trip (sufficient hf) (ha.trans hb) hc
  refine ⟨X,h1,h2,?_,h3⟩
  intro u hu v hv
  rcases le_total u v with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    exact h4 u v hu.1 e hv.2
  rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr e)]
  exact h4 v u hv.1 e hu.2

end Test

namespace Test
theorem finite_test [FiniteDimensional ℝ E] : (∃ X, P.Route X 0) ↔ Formula P (P.count+1) := by
  refine ⟨?_,realize⟩
  rintro ⟨X,h⟩
  obtain ⟨Y,hr,hp⟩ := finite_plan h
  exact from_plan hr hp

end Test

end PL01.Family.Interp.Billiard
