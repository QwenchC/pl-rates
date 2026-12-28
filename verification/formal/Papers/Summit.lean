import Papers.Hill
/-! Paper IV. All subgradients, including those in the interior of a two-dimensional hull. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

open Metric
variable {S : Set R2} {d n g : R2} {m : ℝ}

variable {F : R2 → ℝ} {Y : R2 → Set R2}


lemma between {y : ℝ} (hy : y≠0) (hr : 0<r) :
    ∃ t ∈ uIcc 0 y, 0 < |t-y| ∧ |t-y| ≤ r := by
  rcases lt_or_gt_of_ne hy with h|h
  · let d := min r (-y)
    have hd : 0<d := lt_min hr (neg_pos.mpr h)
    have hm : d ≤ -y := min_le_right _ _
    refine ⟨y+d,?_,?_⟩
    · rw [uIcc_of_ge h.le]
      exact ⟨by linarith,by linarith⟩
    rw [add_sub_cancel_left,abs_of_pos hd]
    exact ⟨hd,min_le_left _ _⟩
  let d := min r y
  have hd : 0<d := lt_min hr h
  have hm : d ≤ y := min_le_right _ _
  refine ⟨y-d,?_,?_⟩
  · rw [uIcc_of_le h.le];exact ⟨by linarith,by linarith⟩
  rw [show y-d-y= -d by ring,abs_neg,abs_of_pos hd]
  exact ⟨hd,min_le_left _ _⟩

lemma summit {f : ℝ → ℝ} (hf : UpperSemicontinuous f)
    (ht : t ∈ uIcc x y) (h1 : f x<f t) (h2 : f y<f t) :
    ∃ u,IsLocalMax f u ∧ f t ≤ f u := by
  obtain ⟨u,hu,hm⟩ := (hf.upperSemicontinuousOn _).exists_isMaxOn ⟨t,ht⟩ isCompact_uIcc
  have h : f t ≤ f u := hm ht
  have hlt : min x y < u := by
    refine lt_of_le_of_ne hu.1 ?_
    intro e
    have he : f (min x y)<f t := by
      rcases le_total x y with h'|h'
      · rwa [min_eq_left h']
      · rwa [min_eq_right h']
    exact (not_lt.mpr h) (e ▸ he)
  have hgt : u < max x y := by
    refine lt_of_le_of_ne hu.2 ?_
    intro e
    have he : f (max x y)<f t := by
      rcases le_total x y with h'|h'
      · rwa [max_eq_right h']
      · rwa [max_eq_left h']
    exact (not_lt.mpr h) (e.symm ▸ he)
  exact ⟨u,hm.isLocalMax (Icc_mem_nhds hlt hgt),h⟩

theorem Landscape.all (L : Landscape F Y ℓ p) (P g : R2)
    (hg : ∀ d : R2,⟪d,g⟫ ≤ peak (Y P) d) : 2*p*F P ≤ ‖g‖^2 := by
  by_contra! h
  have hp := L.hp
  have hf : 0<F P :=
    pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg _) h) (by positivity)
  have hn : P≠0 := fun he => (not_lt.mpr L.at0) (he ▸ hf)
  obtain ⟨r,hr,hh⟩ := interior (L.compact P) (L.nonempty P) (L.pair P hn) hg h
  have h0 : floor F 0 ≤ 0 := (L.below 0).trans L.at0
  have h1 : P 1≠0 := by
    intro he
    have h2 := L.raise P hr hh 0
    rw [he,sub_zero,abs_zero] at h2
    linarith
  obtain ⟨t,ht,ha,hb⟩ := between h1 hr
  have hx : F P < floor F t := by
    have hv := mul_le_mul_of_nonneg_right L.low (sq_nonneg (t-P 1))
    have hs := mul_le_mul_of_nonneg_right hb ha.le
    have hs' : 0 < |t-P 1| ^2 := by positivity
    rw [← sq_abs (t-P 1)] at hv
    have hm := L.raise P hr hh t
    rw [← sq_abs (t-P 1)] at hm
    linarith only [hs',hs,hv,hm]
  obtain ⟨u,hu,hv⟩ := summit L.upper ht ((h0.trans_lt hf).trans hx) ((L.below P).trans_lt hx)
  exact L.no_hill hu ((hf.trans hx).trans_le hv)

end PL01.Family.PG.Fan
