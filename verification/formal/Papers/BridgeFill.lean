import Papers.TraceBridge
/-! A compact maximal graph has no unfilled clock interval. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
namespace Fill
variable {D : Type*} [MetricSpace D] {R : D → D → Prop} {c : D → ℝ}
  {A W : Set D} {x y : D} {a b t : ℝ}


namespace Bridge
variable [ProperSpace D] (H : Bridge R c A a b)
include H

lemma onto (hw : A ⊆ W) (hm : Maximal (Coherent R c a b) W) (ht : t ∈ Icc a b) :
    ∃ z ∈ W, c z=t := by
  have hk := H.compact hw hm
  obtain ⟨x₀,hx₀,hx₀'⟩ := H.lo
  obtain ⟨y₀,hy₀,hy₀'⟩ := H.hi
  obtain ⟨x,hx,mx⟩ := (hk.inter_right (isClosed_le H.cc (continuous_const (y:=t)))).exists_isMaxOn
    ⟨x₀,hw hx₀,hx₀'.le.trans ht.1⟩ H.cc.continuousOn
  obtain ⟨y,hy,my⟩ := (hk.inter_right (isClosed_le (continuous_const (y:=t)) H.cc)).exists_isMinOn
    ⟨y₀,hw hy₀,ht.2.trans hy₀'.ge⟩ H.cc.continuousOn
  rcases (show c x ≤ t from hx.2).eq_or_lt with h|h
  · exact ⟨x,hx.1,h⟩
  rcases (show t ≤ c y from hy.2).eq_or_lt with k|k
  · exact ⟨y,hy.1,k.symm⟩
  have no (z : D) (hz : z ∈ W) : c z ≤ c x ∨ c y ≤ c z := by
    rcases le_total (c z) t with h|h
    · exact Or.inl (mx (show z ∈ _ from ⟨hz,h⟩))
    exact Or.inr (my (show z ∈ _ from ⟨hz,h⟩))
  have xy := h.trans k
  have rxy := H.direct hm.1 hx.1 hy.1 xy.le
  rcases H.divide rxy xy (fun _ hz => ⟨hm.1.2 _ hx.1 _ (hw hz),hm.1.2 _ hy.1 _ (hw hz)⟩) with ⟨z,hz,h1,h2⟩|⟨z,zz,h1,h2,hl,hr⟩
  · exact ((no z (hw hz)).elim h1.not_ge h2.not_ge).elim
  have hi : Coherent R c a b (insert z W) := by
    have he (w : D) (he : w ∈ W) : R w z ∨ R z w := by
      rcases no w he with l|r
      · exact .inl (hl _ (H.direct hm.1 he hx.1 l) (H.direct hm.1 he hy.1 (l.trans xy.le)))
      exact .inr (hr _ (H.direct hm.1 hx.1 he (xy.le.trans r)) (H.direct hm.1 hy.1 he r))
    constructor
    · rintro w (rfl|hw')
      · exact ⟨(hm.1.1 _ hx.1).1.trans h1.le,h2.le.trans (hm.1.1 _ hy.1).2⟩
      exact hm.1.1 _ hw'
    rintro w (rfl|hw') u (rfl|hu)
    · exact .inl zz
    · exact (he _ hu).symm
    · exact he _ hw'
    exact hm.1.2 _ hw' _ hu
  have hz := hm.2 hi (subset_insert _ _) (mem_insert z W)
  exact ((no z hz).elim h1.not_ge h2.not_ge).elim

theorem fill :
    ∃ f : ℝ → D, (∀ s ∈ Icc a b, c (f s)=s) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → R (f s) (f t)) ∧
      ∀ x ∈ A, f (c x)=x := by
  obtain ⟨W,hw,hm⟩ := maximal_graph H.raw
  obtain ⟨x,hx,_⟩ := H.lo
  have : Nonempty D := ⟨x⟩
  choose! f hf he using fun t ht => H.onto hw hm (t:=t) ht
  refine ⟨f,he,fun s hs t ht hst => H.direct hm.1 (hf s hs) (hf t ht)
    (by rw [he _ hs,he _ ht];exact hst),?_⟩
  intro y hy
  have hh := H.raw.1 _ hy
  exact H.strict (H.direct hm.1 (hf _ hh) (hw hy) (he _ hh).le) (he _ hh)
end Bridge

end Fill

end PL01.Family.Interp.Billiard
