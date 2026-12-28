import Family.ALaw
/-! A maximal active set occupies one entire interval. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp
namespace Arcs
open Module Submodule
variable {ι : Type*} [Fintype ι] {g : ι → E} {I J : Finset ι}
variable {a b c d r s t z : ℝ} {x y q : E} {U : ℝ → E} {Z : ℝ → ℝ}

omit [CompleteSpace E]
open scoped Classical

omit [Fintype ι] in
lemma crossing (hs : Z a ≤ Z s)
    (hl : ‖U s-U a‖ ≤ (Z s-Z a)*‖q‖)
    (hr : ‖U b-U s‖ ≤ (Z b-Z s)*‖q‖)
    (ha : ⟪q,U a⟫=Z a*‖q‖^2) (hb : ⟪q,U b⟫=Z b*‖q‖^2) :
    U s-U a=(Z s-Z a) • q := by
  have hh := (real_inner_le_norm q (U b-U s)).trans
    (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  rw [inner_sub_right,hb] at hh
  have hq := pow_le_pow_left₀ (norm_nonneg _) hl 2
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hk : ‖U s-U a-(Z s-Z a) • q‖^2 ≤ 0 := by
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm q (U s-U a),
      inner_sub_right,ha,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs)]
    linarith only [hq,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hs)]
  nlinarith only [hk]

lemma Peak.gap (h : Law g U Z a b) (H : Peak g U Z I a b)
    (hl : ∀ u v, a ≤ u → u < v → v ≤ b → (∀ w ∈ Ioo u v, tag g U Z w ≠ I) →
      ‖U v-U u‖ ≤ (Z v-Z u)*‖normal g I‖)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : Hit g I (U s) (Z s)) (ht' : Hit g I (U t) (Z t)) :
    ∀ w ∈ Icc s t, Hit g I (U w) (Z w) := by
  intro w hw
  by_contra hn
  let C := {v ∈ Icc a b | Hit g I (U v) (Z v)}
  have hc : IsCompact C := h.closed I
  obtain ⟨u,hu,hu'⟩ := (hc.inter_right (isClosed_Iic (a:=w))).exists_isMaxOn
    (show (C ∩ Iic w).Nonempty from ⟨s,⟨hs,hs'⟩,hw.1⟩) continuousOn_id
  obtain ⟨v,hv,hv'⟩ := (hc.inter_right (isClosed_Ici (a:=w))).exists_isMinOn
    (show (C ∩ Ici w).Nonempty from ⟨t,⟨ht,ht'⟩,hw.2⟩) continuousOn_id
  have huw : u < w := lt_of_le_of_ne hu.2 (by rintro rfl;exact hn hu.1.2)
  have hwv : w < v := lt_of_le_of_ne hv.2 (by rintro rfl;exact hn hv.1.2)
  have hm : w ∈ Icc a b := ⟨hs.1.trans hw.1,hw.2.trans ht.2⟩
  have h₁ := hl u w hu.1.1.1 huw hm.2 (by
    intro i hi he
    have hi' := tagged g U Z i
    rw [he] at hi'
    exact (not_le.mpr hi.1) (hu' (show i ∈ C ∩ Iic w from
      ⟨⟨⟨hu.1.1.1.trans hi.1.le,hi.2.le.trans hm.2⟩,hi'⟩,hi.2.le⟩)))
  have h₂ := hl w v hm.1 hwv hv.1.1.2 (by
    intro i hi he
    have hi' := tagged g U Z i
    rw [he] at hi'
    exact (not_le.mpr hi.2) (hv' (show i ∈ C ∩ Ici w from
      ⟨⟨⟨hm.1.trans hi.1.le,hi.2.le.trans hv.1.1.2⟩,hi'⟩,hi.1.le⟩)))
  have hq := H.slope h
  have hi (z : ℝ) (he : Hit g I (U z) (Z z)) :
      ⟪normal g I,U z⟫=Z z*‖normal g I‖^2 := by
    rw [he.inner hq (normal_mem _ _),real_inner_self_eq_norm_sq]
  have he := crossing (h.up hu.1.1 hm huw.le)
    h₁ h₂ (hi u hu.1.2) (hi v hv.1.2)
  apply hn
  intro i hi'
  rw [sub_eq_iff_eq_add.mp he,inner_add_right,real_inner_smul_right,hq i hi',hu.1.2 i hi']
  ring
