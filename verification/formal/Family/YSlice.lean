import Family.YTrack
/-! Select a closed subinterval between two moving levels by first and last crossing. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w C η z a b d : ℝ} {F G : Smooth E} {x y : E}
variable {f g q : ℝ → ℝ}

lemma meet (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) (hab : a≤b)
    (ha : f a≤g a) (hb : g b≤f b) :
    {h∈Icc a b | f h=g h}.Nonempty := by
  obtain ⟨h,hh,he⟩ := intermediate_value_Icc hab (hf.sub hg)
    (show (0:ℝ)∈Icc ((f-g) a) ((f-g) b) from ⟨sub_nonpos.mpr ha,sub_nonneg.mpr hb⟩)
  exact ⟨h,hh,sub_eq_zero.mp he⟩

lemma compact_meet (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    IsCompact {h∈Icc a b | f h=g h} :=
  (isCompact_Icc (a:=a) (b:=b)).of_isClosed_subset
    (isClosed_Icc.isClosed_eq hf hg) fun _ hh => hh.1

/-- A complete traversal of a strip bounded by two moving graphs.
    No monotonicity of the traversing graph is needed. -/
theorem traversal (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hab : a≤b)
    (ha : f a≤g a) (hb : q b≤f b) (hord : ∀ h∈Icc a b,g h<q h) :
    ∃ s t, s≤t ∧ Icc s t ⊆ Icc a b ∧ f s=g s ∧ f t=q t ∧
      ∀ h∈Icc s t,g h≤f h ∧ f h≤q h := by
  have hb' := (hord b (right_mem_Icc.mpr hab)).le.trans hb
  obtain ⟨s,⟨hs,hsa⟩,hs'⟩ := (compact_meet hf hg).exists_isMaxOn
    (meet hf hg hab ha hb') continuousOn_id
  have hs0 : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
  have hs1 := hsa.le.trans (hord s hs).le
  have hf' := hf.mono hs0
  have hq' := hq.mono hs0
  obtain ⟨t,⟨ht,htb⟩,ht'⟩ := (compact_meet hf' hq').exists_isMinOn
    (meet hf' hq' hs.2 hs1 hb) continuousOn_id
  refine ⟨s,t,ht.1,Icc_subset_Icc hs.1 ht.2,hsa,htb,?_⟩
  intro h hh
  have ha' := hs.1.trans hh.1
  have hb'' := hh.2.trans ht.2
  constructor
  · by_contra! he
    have hu : Icc h b ⊆ Icc a b := Icc_subset_Icc ha' le_rfl
    obtain ⟨k,hk,heq⟩ := meet (hf.mono hu) (hg.mono hu) hb'' he.le hb'
    have hk' : k ≤ s := hs' ⟨hu hk,heq⟩
    have hx := le_antisymm hk.1 (hk'.trans hh.1)
    exact he.ne (hx.symm ▸ heq)
  by_contra! he
  have hu : Icc s h ⊆ Icc s b := Icc_subset_Icc le_rfl hb''
  obtain ⟨k,hk,heq⟩ := meet (hf'.mono hu) (hq'.mono hu) hh.1 hs1 he.le
  have hk' : t≤k := ht' ⟨hu hk,heq⟩
  have hx := le_antisymm hk.2 (hh.2.trans hk')
  exact he.ne (hx ▸ heq.symm)

end Relative
end PL01.Family
