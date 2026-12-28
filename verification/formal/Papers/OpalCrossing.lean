import Papers.OpalIdentity
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

structure Rising (f : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : ContinuousOn f (Icc a b)
  slope : ∀ x∈Icc a b,f x=0 → 0<deriv f x
namespace Rising
variable {f : ℝ → ℝ} (H : Rising f a b)
include H
lemma near (hx : x∈Icc a b) (he : f x=0) :
    ∀ᶠ y in 𝓝[≠] x, 0<(f y-f x)/(y-x) := by
  have h := H.slope x hx he
  have hp := hasDerivAt_iff_tendsto_slope.mp (differentiableAt_of_deriv_ne_zero h.ne').hasDerivAt
  simpa only [slope_def_field] using hp.eventually (lt_mem_nhds h)
lemma right (hx : x∈Icc a b) (he : f x=0) (h : x<y) :
    ∃ t∈Ioo x y,0<f t := by
  obtain ⟨u,hu,hp⟩ := (((H.near hx he).filter_mono (nhdsGT_le_nhdsNE x)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT h))).exists
  rw [he,sub_zero] at hu
  exact ⟨u,hp,((div_pos_iff.mp hu).resolve_right (fun h₀ => (sub_pos.mpr hp.1).not_ge h₀.2.le)).1⟩
lemma left (hy : y∈Icc a b) (he : f y=0) (h : x<y) :
    ∃ t∈Ioo x y,f t<0 := by
  obtain ⟨u,hu,hp⟩ := (((H.near hy he).filter_mono (nhdsLT_le_nhdsNE y)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT h))).exists
  rw [he,sub_zero] at hu
  rcases div_pos_iff.mp hu with hh|hh
  · linarith [hp.2,hh.2]
  exact ⟨u,hp,hh.1⟩

lemma propagate (hx : x∈Icc a b) (hy : y∈Icc a b) (h : x≤y) (hp : 0<f x) : 0<f y := by
  by_contra! hn
  have hc : ContinuousOn f (Icc x y) := H.cont.mono (Icc_subset_Icc hx.1 hy.2)
  let g := fun t => f (max x (min t y))
  have hg : Continuous g := hc.comp_continuous
    (continuous_const.max (continuous_id'.min continuous_const))
    (fun _ => ⟨le_max_left _ _,max_le h (min_le_right _ _)⟩)
  have he (t : ℝ) (ht : t∈Icc x y) : g t=f t := by
    simp [g,min_eq_left ht.2,max_eq_right ht.1]
  let S := Icc x y ∩ g ⁻¹' {0}
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
  obtain ⟨t,ht,hh⟩ := intermediate_value_Icc' h hc (show (0:ℝ)∈Icc (f y) (f x) from ⟨hn,hp.le⟩)
  obtain ⟨r,hr,hm⟩ := hs.exists_isLeast ⟨t,ht,(he t ht).trans hh⟩
  have hz : f r=0 := (he _ hr.1).symm.trans hr.2
  have hxr : x<r := lt_of_le_of_ne hr.1.1 (by intro e;rw [e,hz] at hp;exact lt_irrefl _ hp)
  obtain ⟨s,hl,hf⟩ := H.left ⟨hx.1.trans hr.1.1,hr.1.2.trans hy.2⟩ hz hxr
  obtain ⟨u,hu,h₀⟩ := intermediate_value_Icc' hl.1.le
    (hc.mono (Icc_subset_Icc_right (hl.2.le.trans hr.1.2))) (show (0:ℝ)∈Icc (f s) (f x) from
    ⟨hf.le,hp.le⟩)
  have hu' : u∈Icc x y := ⟨hu.1,hu.2.trans (hl.2.le.trans hr.1.2)⟩
  exact (hu.2.trans_lt hl.2).not_ge (hm ⟨hu',(he _ hu').trans h₀⟩)
end Rising

end PL01.Family.TwoQuery.Slate
