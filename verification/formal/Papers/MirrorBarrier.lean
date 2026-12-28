import Papers.MirrorGate
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

/-- A strict lower barrier tested at contacts, in backwards time. -/
lemma backward (hc : ∀ t∈Icc a b, ContinuousAt f t) (hb : 0<f b)
    (hd : ∀ t∈Icc a b, f t=0 → ∃ u<0, HasDerivAt f u t)
    (ht : t∈Icc a b) : 0<f t := by
  by_contra! h
  have h₁ : ContinuousOn f (Icc a b) := fun x hx => (hc x hx).continuousWithinAt
  have h₂ := h₁.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a:=0))
  have hi : IsCompact (Icc a b ∩ f ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset h₂ inter_subset_left
  obtain ⟨x,⟨hx,hz⟩,hs⟩ := hi.exists_isGreatest ⟨t,ht,h⟩
  change f x≤0 at hz
  have hxb := hx.2.lt_of_ne (by rintro rfl;linarith)
  have hpos : ∀ᶠ y in 𝓝[>] x, 0<f y := by
    filter_upwards [Ioo_mem_nhdsGT hxb] with y hy
    by_contra! h'
    exact hy.1.not_ge (hs (show y ∈ Icc a b ∩ f ⁻¹' Iic 0 from
      ⟨⟨hx.1.trans hy.1.le,hy.2.le⟩,h'⟩))
  have hn : 0≤f x := ge_of_tendsto (hc x hx).continuousWithinAt (hpos.mono fun _ h => h.le)
  obtain ⟨u,hu,hf⟩ := hd _ hx (le_antisymm hz hn)
  have he := hf.tendsto_slope.mono_left (show 𝓝[>] x ≤ 𝓝[≠] x from
    nhdsWithin_mono _ (fun _ hy => (ne_of_gt hy)))
  apply hu.not_ge
  apply ge_of_tendsto he
  filter_upwards [hpos,self_mem_nhdsWithin] with y hy hxy
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hz.trans hy.le)) (sub_nonneg.mpr (mem_Ioi.mp hxy).le)

end PL01.Family.PG.Transfer.Seed.Mirror
