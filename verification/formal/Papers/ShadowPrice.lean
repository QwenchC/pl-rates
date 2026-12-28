import Papers.Rides
/-! A comparison with a dual arc. Competitors need no differentiability. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.Anchor
open PG (R2 dot norm2)
variable {a l T d r t s b c p k : ℝ}


variable {g w : E} {X U Z : ℝ → E}

omit [InnerProductSpace ℝ E] in
lemma Rides.cont (hl : 0 ≤ l) (H : Rides a l d T w g X) :
    ContinuousOn X (Icc 0 T) := by
  have h : LipschitzOnWith ⟨l,hl⟩ X (Icc 0 T) :=
    lipschitzOnWith_iff_norm_sub_le.mpr fun x hx y hy => H.short x hx y hy
  exact h.continuousOn

lemma slope_cost (h : Rides a l d T w g X) (ht : t ∈ Icc (0:ℝ) T)
    (hs : s ∈ Icc (0:ℝ) T) (hlt : t < s) (U Z : ℝ → E) :
    slope (fun x => ⟪U x,X x-Z x⟫) t s ≤
    ⟪slope U t s,X s-Z s⟫ + l*‖U t‖ - ⟪U t,slope Z t s⟫ := by
  have e := (real_inner_le_norm (U t) (X s-X t)).trans
    (mul_le_mul_of_nonneg_left (h.short s hs t ht) (norm_nonneg _))
  rw [abs_of_pos (sub_pos.mpr hlt),inner_sub_right] at e
  simp only [slope_def_field,slope_def_module,real_inner_smul_left,real_inner_smul_right,
    inner_sub_left,inner_sub_right]
  have hp := sub_pos.mpr hlt
  field_simp
  linarith only [e]

lemma comparison (hl : 0 ≤ l) (h : Rides a l d T w g X)
    (hb : 0 ≤ b) (hc : c ≤ T) (hbc : b ≤ c)
    (hU : ContinuousOn U (Icc b c)) (hZ : ContinuousOn Z (Icc b c))
    (hd : ∀ t ∈ Ico b c, ∃ u z, HasDerivAt U u t ∧ HasDerivAt Z z t ∧
      ⟪u,X t-Z t⟫ + l*‖U t‖ ≤ ⟪U t,z⟫) :
    ⟪U c,X c-Z c⟫ ≤ ⟪U b,X b-Z b⟫ := by
  let f := fun t => ⟪U t,X t-Z t⟫
  have hX := (h.cont hl).mono (Icc_subset_Icc hb hc)
  have hf : ContinuousOn f (Icc b c) := hU.inner (hX.sub hZ)
  apply image_le_of_liminf_slope_right_le_deriv_boundary (B:=fun _ => f b)
    (B':=fun _ => 0) hf le_rfl continuousOn_const
    (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt) _ (right_mem_Icc.mpr hbc)
  intro t ht r hr
  obtain ⟨u,z,hu,hz,he⟩ := hd t ht
  have hx := (hX.sub hZ).continuousWithinAt (Ico_subset_Icc_self ht)
  have hx' : Tendsto (fun s => X s-Z s) (𝓝[>] t) (𝓝 (X t-Z t)) := by
    apply hx.mono_of_mem_nhdsWithin
    filter_upwards [Ioc_mem_nhdsGT ht.2] with s hs using ⟨ht.1.trans hs.1.le,hs.2⟩
  have du := (hasDerivAt_iff_tendsto_slope.mp hu).mono_left (nhdsGT_le_nhdsNE t)
  have dz := (hasDerivAt_iff_tendsto_slope.mp hz).mono_left (nhdsGT_le_nhdsNE t)
  have hv := ((du.inner (𝕜:=ℝ) hx').add_const (l*‖U t‖)).sub
    ((tendsto_const_nhds (x:=U t)).inner (𝕜:=ℝ) dz)
  apply Eventually.frequently
  filter_upwards [hv.eventually (gt_mem_nhds ((sub_nonpos.mpr he).trans_lt hr)),
    Ioc_mem_nhdsGT ht.2] with s hs hs'
  exact (slope_cost h ⟨hb.trans ht.1,ht.2.le.trans hc⟩
    ⟨hb.trans (ht.1.trans hs'.1.le),hs'.2.trans hc⟩ hs'.1 U Z).trans_lt hs

end Interp.Anchor
end PL01.Family
