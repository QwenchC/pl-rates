import Papers.WeaveSmooth
import Papers.WeaveBalance
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

def Tail (B : Seed p ℓ β L) (T : ℝ → ℝ) (c : ℝ) :=
  ∀ t∈B.arcSet,0≤ t → B.drop T c t=0
namespace Scope
variable (H : Scope B c)
include H

theorem interior (D : Window B c ε) : B.Interior (patch B c ε) c :=
  ⟨fun _ ht => H.patch_room ε ht,fun _ ht =>
    drop_nn (H.patch_room ε ht) (H.patch_bounds D ht).1,
    fun _ ht => true_ps (H.patch_room ε ht) (H.patch_bounds D ht).2,H.patch_out ε⟩

theorem tail (D : Window B c ε) : Tail B (patch B c ε) c := by
  intro t ht h
  apply drop_zero (H.patch_room ε ht)
  exact (local_eq B c (patch_end B c D.1 h)).1.trans (H.exact_law ht)

theorem built : ∃ T, B.Interior T c ∧ Tail B T c ∧ T B.z=mark B := by
  obtain ⟨ε,D⟩ := H.window
  exact ⟨_,H.interior D,H.tail D,(patch_end B c D.1 B.run.hz.le).eq_of_nhds.trans H.term⟩
end Scope

lemma sign_rule (I : B.Interior T c) (h : Tail B T c) (hk : 0<k) (ht : t∈B.arcSet) :
    (B.flow k).t t*(B.book T c k).D t≤0 := by
  change t*B.S t/B.v*(B.scaleM T k t*B.drop T c t)≤0
  rcases le_total 0 t with hh|hh
  · rw [h t ht hh,mul_zero,mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hh
      (I.room t ht).hs) B.vp'.le)
    (mul_nonneg ((I.room t ht).pos_scale hk).le (I.drop t ht))

theorem radial_weight {M : Frame p ℓ} (D : M.Spot B.z) (hl : ℓ≤3/4) (hb : B.Radial) :
    ∃ T, B.Interior T (B.blend T) ∧ Tail B T (B.blend T) := by
  obtain ⟨T,h,g,e⟩ := (radialScope D hl hb).built
  have hu : B.blend T=gate B := by rw [blend,exitCost,U,e];rfl
  exact ⟨T,by rw [hu];exact ⟨h,g⟩⟩

theorem straight_weight {M : Frame p ℓ} (D : M.Spot B.z) (hl : ℓ≤3/4) (hb : B.Straight) :
    ∃ T, B.Interior T 1 ∧ Tail B T 1 := by
  obtain ⟨T,h,g,_⟩ := (straightScope D hl hb).built
  exact ⟨T,h,g⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
