import Papers.SprucePanel
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}
variable {a b c : ℝ} {f g : ℝ → ℝ}

structure Falling (I : Set ℝ) : Prop where
  slope : ∀ t∈I,HasDerivWithinAt objective (-decay t) I t
  cont : ContinuousOn decay I
  pos : ∀ t∈I,0<decay t
  strict : StrictAntiOn decay I

lemma Panel.falling (L : Panel a b F g) : Falling (partI a b) := by
  have hc : ContinuousOn g (partI a b) := fun t ht => (L.analytic _ ht).continuousAt.continuousWithinAt
  have hs := strictAntiOn_of_deriv_neg ((convex_Icc a b).inter (convex_Ioo 0 1)) hc
    (fun _ ht => L.down _ (interior_subset ht))
  refine ⟨?_,hc.congr (fun t ht => L.matchG t ht),?_,hs.congr (fun t ht => (L.matchG _ ht).symm)⟩
  · intro t ht
    rw [L.matchG _ ht]
    exact (L.deriv_at ht).hasDerivWithinAt.congr (fun r hr => L.matchQ _ hr) (L.matchQ _ ht)
  intro t ht
  rw [L.matchG _ ht]
  exact L.pos _ ht

lemma corner_union (hab : a≤b) (hbc : b≤c) : partI a c=partI a b∪partI b c := by
  ext t
  simp only [partI,mem_union,mem_inter_iff,mem_Icc,mem_Ioo]
  rcases le_total t b with ht|ht
  · exact ⟨fun h => .inl ⟨⟨h.1.1,ht⟩,h.2⟩,fun h =>
      h.elim (fun q => ⟨⟨q.1.1,q.1.2.trans hbc⟩,q.2⟩) (fun q => ⟨⟨hab.trans q.1.1,q.1.2⟩,q.2⟩)⟩
  exact ⟨fun h => .inr ⟨⟨ht,h.1.2⟩,h.2⟩,fun h =>
    h.elim (fun q => ⟨⟨q.1.1,q.1.2.trans hbc⟩,q.2⟩) (fun q => ⟨⟨hab.trans q.1.1,q.1.2⟩,q.2⟩)⟩

lemma Falling.join (A : Falling (partI a b)) (B : Falling (partI b c))
    (hab : a≤b) (hbc : b≤c) (h : b∈Ioo (0:ℝ) 1) : Falling (partI a c) := by
  have hl : b∈partI a b := ⟨right_mem_Icc.mpr hab,h⟩
  have hr : b∈partI b c := ⟨left_mem_Icc.mpr hbc,h⟩
  have local_pair (x : ℝ) (hx : x∈partI a c) :
      HasDerivWithinAt objective (-decay x) (partI a c) x ∧ ContinuousWithinAt decay (partI a c) x := by
    rcases lt_trichotomy x b with ht|rfl|ht
    · have hu : x∈partI a b := ⟨⟨hx.1.1,ht.le⟩,hx.2⟩
      have he : partI a b∈𝓝[partI a c] x := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)]
          with y hy hh using ⟨⟨hy.1.1,le_of_lt hh⟩,hy.2⟩
      exact ⟨(A.slope _ hu).mono_of_mem_nhdsWithin he,(A.cont _ hu).mono_of_mem_nhdsWithin he⟩
    · rw [corner_union hab hbc]
      exact ⟨(A.slope _ hl).union (B.slope _ hr),(A.cont _ hl).union (B.cont _ hr)⟩
    have hu : x∈partI b c := ⟨⟨ht.le,hx.1.2⟩,hx.2⟩
    have he : partI b c∈𝓝[partI a c] x := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)]
        with y hy hh using ⟨⟨le_of_lt hh,hy.1.2⟩,hy.2⟩
    exact ⟨(B.slope _ hu).mono_of_mem_nhdsWithin he,(B.cont _ hu).mono_of_mem_nhdsWithin he⟩
  refine ⟨fun t ht => (local_pair t ht).1,fun t ht => (local_pair t ht).2,?_,?_⟩
  · rw [corner_union hab hbc]
    exact fun t ht => Or.elim ht (A.pos t) (B.pos t)
  intro x hx y hy hxy
  rcases le_or_gt y b with ht|ht
  · exact A.strict ⟨⟨hx.1.1,hxy.le.trans ht⟩,hx.2⟩ ⟨⟨hy.1.1,ht⟩,hy.2⟩ hxy
  rcases le_or_gt b x with hu|hu
  · exact B.strict ⟨⟨hu,hx.1.2⟩,hx.2⟩ ⟨⟨ht.le,hy.1.2⟩,hy.2⟩ hxy
  exact (B.strict hr ⟨⟨ht.le,hy.1.2⟩,hy.2⟩ ht).trans
    (A.strict ⟨⟨hx.1.1,hu.le⟩,hx.2⟩ hl hu)

end PL01.Family.TwoQuery.Slate
