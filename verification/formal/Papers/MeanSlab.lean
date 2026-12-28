import Papers.MeanStar
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}
namespace Prepared
variable (F : Prepared M)
include F

lemma last_target (hz : 0<z) (hu : z≤J)
    (hm : ∀ i : ℚ,0< i → (i:ℝ)<z → objective z p ≤ objective z (M.label i)) :
    ∃ q∈M.ordinary J,idx q=z ∧ objective z p≤objective z q := by
  let S := M.ordinary J ∩ {v | objective z p≤objective z v}
  have hk : IsCompact S := (F.compact_rows (hz.le.trans hu)).inter_right
    (isClosed_le continuous_const (by unfold objective;fun_prop))
  have he : z∈idx '' S := by
    by_contra h
    have h₀ := ((hk.image idx_cont).isClosed.isOpen_compl.mem_nhds
      (show z∈(idx '' S)ᶜ from h))
    obtain ⟨a,b,⟨ha,hb⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp h₀
    obtain ⟨i,hi,hj⟩ := exists_rat_btwn (max_lt ha hz)
    have hi' : 0< i := by exact_mod_cast (max_lt_iff.mp hi).2
    have hq : M.label i∈S :=
      ⟨subset_closure ⟨i,⟨hi',hj.le.trans hu⟩,rfl⟩,hm i hi' hj⟩
    exact (h (show (i:ℝ)∈Ioo a b from ⟨(max_lt_iff.mp hi).1,hj.trans hb⟩))
      ⟨M.label i,hq,rfl⟩
  obtain ⟨v,hv,he⟩ := he
  exact ⟨v,hv.1,he,hv.2⟩

lemma all_comparisons (hJ : 0≤J) (hp : p∈closedConvexHull ℝ (M.points J))
    (hz : z∈Icc 0 J) (hi : idx p≤z) (hs : objective z p≤objective z M.star)
    (hm : ∀ i : ℚ,0< i → (i:ℝ)<z → objective z p ≤ objective z (M.label i)) :
    M.target z≤M.gain p := by
  rcases hz.1.eq_or_lt with e|e
  · subst z;exact F.at_zero hJ hp hi hs
  obtain ⟨q,hq,rfl,hv⟩ := F.last_target e hz.2 hm
  exact F.interior hJ hp hq e hi hv

/-- A compact bad set admits finitely many strictly cheaper single-label
witnesses. They work simultaneously for every z in this slab. -/
theorem finite_slab (hJ : 0≤J) (he : 0<ε) :
    ∃ s : Finset ℚ,Menu.Within s J ∧
      ∀ t : Finset ℚ,s ⊆ t → Menu.Within t J → ∀ z∈Icc 0 J,∀ p,M.Optimal t z p →
        M.target z≤M.gain p+ε := by
  let H := closedConvexHull ℝ (M.points J)
  let bad : Set (ℝ × Label) := (Icc 0 J ×ˢ H) ∩
    ({v | idx v.2≤v.1} ∩ {v | objective v.1 v.2≤objective v.1 M.star} ∩
     {v | M.gain v.2+ε≤M.target v.1})
  have hcompact : IsCompact bad :=
    (isCompact_Icc.prod (hull_compact (F.compact_labels hJ))).inter_right
      (((isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by unfold objective;fun_prop) (by unfold objective;fun_prop))).inter
        (isClosed_le (by fun_prop) (by fun_prop)))
  let D := {i : ℚ // 0< i ∧ (i:ℝ)≤J}
  let U (i : D) : Set (ℝ × Label) := {v |
    (i.val:ℝ)<v.1 ∧ objective v.1 (M.label i.val)<objective v.1 v.2}
  have ho (i : D) : IsOpen (U i) :=
    (isOpen_lt (f:=fun _ : ℝ × Label => (i.val:ℝ)) continuous_const continuous_fst).inter
      (isOpen_lt (f:=fun v : ℝ × Label => objective v.1 (M.label i.val))
        (g:=fun v => objective v.1 v.2) (by unfold objective;fun_prop) (by unfold objective;fun_prop))
  have hall : bad ⊆ ⋃ i,U i := by
    rintro ⟨z,p⟩ ⟨⟨hz,hp⟩,⟨hi,hs⟩,ha⟩
    by_contra h
    have hm (i : ℚ) (fi : 0< i) (hj : (i:ℝ)<z) : objective z p≤objective z (M.label i) := by
      by_contra! hu
      exact h (mem_iUnion.mpr ⟨⟨i,fi,hj.le.trans hz.2⟩,hj,hu⟩)
    exact (lt_add_of_pos_right _ he).not_ge (ha.trans (F.all_comparisons hJ hp hz hi hs hm))
  obtain ⟨r,hr⟩ := hcompact.elim_finite_subcover U ho hall
  refine ⟨r.image Subtype.val,?_,?_⟩
  · intro i hi
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hi
    exact v.property
  intro t hrt ht z hz p hm
  by_contra! hb
  have hbad : (z,p)∈bad :=
    ⟨⟨hz,hull_mono (kept_sub ht) hm.1⟩,⟨hm.2.1,hm.2.2 _ (Or.inl F.star)
      (F.iz.trans_le hz.1)⟩,hb.le⟩
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hr hbad)
  have hit := hrt (Finset.mem_image_of_mem Subtype.val hi)
  exact hu.2.not_ge (hm.2.2 _ (Or.inr ⟨i.val,hit,rfl⟩) hu.1.le)

end Prepared

end PL01.Family.Coin.Noise.Mean
