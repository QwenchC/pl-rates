import Papers.WeaveWindow
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

lemma local_eq (B : Seed p ℓ β L) (c : ℝ) (h : X =ᶠ[𝓝 t] Y) :
    excess B c X t=excess B c Y t ∧ crest B c X t=crest B c Y t := by
  unfold crest surplus excess Ω U Seed.back j
  rw [h.eq_of_nhds,h.deriv_eq]
  exact ⟨rfl,rfl⟩

namespace Scope
variable (H : Scope B c)
include H

lemma patch_room (ε : ℝ) (ht : t∈B.arcSet) : B.Room (patch B c ε) c t :=
  fuse_room ((nightfall ht).within H) (H.active ht) (ramp_d _ _) (ramp_mem _ _)

lemma inner (D : Window B c ε) (ht : t∈B.arcSet) (h : t∈Icc (-(2*ε)) 0) :
    0≤excess B c (patch B c ε) t ∧ 0≤crest B c (patch B c ε) t := by
  obtain ⟨he,hf⟩ := D.2 t h
  have hn := (nightfall ht).within H
  have hr := H.active ht
  have hd := ramp_d ε t
  have hw := hn.hw
  have r := ramp_mem ε t
  have h0 := r.1
  have h1 := sub_nonneg.mpr r.2
  have h2 := sub_nonneg.mpr he
  have h3 : 0≤deriv (ramp ε) t := (ramp_mono D.1).deriv_nonneg
  have hc := mul_nonpos_of_nonneg_of_nonpos H.cp.le h.2
  have hv := sub_pos.mpr (hc.trans_lt B.vp')
  have hs := hn.hs
  have ht' := sub_pos.mpr hn.angle
  have hb := H.night_crest ht h.2
  have ht₁ := (H.night_excess ht h.2).le
  constructor
  · rw [patch,excess_blend hn hr hd,H.exact_law ht,combo]
    have h4 := transition_pos hn
    positivity
  rw [patch,crest_blend hn hr hd r,combo]
  have eq : settled B c t=crest B c (target B c) t := by
    rw [settled,crest,H.exact_law ht,mul_zero,add_zero]
  rw [eq] at hf
  have hs' : 0≤ slack B c (night B) (target B c) t := by
    unfold slack
    rw [mul_assoc (B.S t^2)]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg_of_nonpos_of_nonpos
      h.2 (sub_nonpos.mpr (hc.trans B.vp'.le)))) (sq_nonneg _)
  have h₄ : 0≤B.S t*(B.v-c*t)*(B.v-t*B.S t)*(w t*deriv (ramp ε) t*
      (target B c t-night B t)) := by positivity
  have h₅ := mul_nonneg h0 (sub_nonneg.mpr hf)
  linarith only [h₄,h₅,mul_nonneg h1 hb,mul_nonneg (sq_nonneg (ramp ε t)) hs']

lemma patch_bounds (D : Window B c ε) (ht : t∈B.arcSet) :
    0≤excess B c (patch B c ε) t ∧ 0≤crest B c (patch B c ε) t := by
  rcases le_total 0 t with h|h
  · obtain ⟨h1,h2⟩ := local_eq B c (patch_end B c D.1 h)
    rw [h1,h2,H.exact_law ht]
    exact ⟨le_rfl,H.right_crest ht h⟩
  rcases lt_or_ge t (-(2*ε)) with he|he
  · obtain ⟨h1,h2⟩ := local_eq B c (patch_start B c D.1 he)
    rw [h1,h2]
    exact ⟨(H.night_excess ht h).le,H.night_crest ht h⟩
  exact H.inner D ht ⟨he,h⟩
end Scope

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
