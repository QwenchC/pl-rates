import Papers.ReadEnergy
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Saturated
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {F G : Smooth E} {x y : E}

def Low (H : Interior p ℓ) (e h : ℝ) := 0<h ∧ h≤ steps H e 0
def High (H : Interior p ℓ) (e h : ℝ) := h<0 ∨ stop (param H) e≤h

def Mark (H : Interior p ℓ) (e h η : ℝ) :=
  (Low H e h ∧ η=p) ∨ (High H e h ∧ η=1) ∨
    ∃ z>0, h=steps H e z ∧ η=energyAt (param H) z

lemma compatible (H : Interior p ℓ) (U : Mark H e h η) (V : Mark H e k η) :
    (Low H e h ∧ Low H e k) ∨ (High H e h ∧ High H e k) ∨ h=k := by
  have hp (z : ℝ) (hz : 0<z) : p<energyAt (param H) z := by
    simpa only [param_p] using Schedule.energyAt_gt (param H) hz
  rcases U with ⟨A,rfl⟩|⟨A,rfl⟩|⟨z,hz,rfl,rfl⟩
  · rcases V with ⟨B,_⟩|⟨_,h1⟩|⟨w,hw,_,h1⟩
    · exact .inl ⟨A,B⟩
    · exact (H.hp'.ne h1).elim
    exact ((hp w hw).ne h1).elim
  · rcases V with ⟨_,h1⟩|⟨B,_⟩|⟨w,_,_,h1⟩
    · exact (H.hp'.ne h1.symm).elim
    · exact .inr (.inl ⟨A,B⟩)
    exact ((Schedule.energyAt_lt (param H) w).ne h1.symm).elim
  rcases V with ⟨_,h1⟩|⟨_,h1⟩|⟨w,hw,rfl,h1⟩
  · exact ((hp z hz).ne h1.symm).elim
  · exact ((Schedule.energyAt_lt (param H) z).ne h1).elim
  rw [(energyAt_strict (param H)).injOn hz.le hw.le h1]
  exact .inr (.inr rfl)

lemma negative_energy (H : Interior p ℓ) (hh : h<0) (he : 0≤e)
    (U : Admissible F p ℓ) (hs : Step F.g h e x y)
    (hy : F.f y=factorSq p ℓ h e*F.f x) :
    ‖F.g x‖^2=2*F.f x ∧ ‖F.g y‖^2=2*F.f y := by
  have hr : 1<amp h e := by
    rw [amp,abs_of_pos (by linarith only [hh] : 0<1-h)]
    linarith only [hh,mul_nonneg (abs_nonneg h) he]
  rw [negative H.valid hh.le he] at hy
  have ht : ‖y-(x-F.g x)‖ ≤ amp h e*‖F.g x‖ := by
    rw [show y-(x-F.g x)=y-(x-h • F.g x)+(1-h) • F.g x by module]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,amp]
    unfold Step at hs
    linarith only [hs]
  have hv := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [mul_pow] at hv
  have hl : Strong F (param H).lower := by rw [param_lower];exact U.lower
  have hu := slack_nn hl (upper_quad F x) y
  unfold slack at hu
  have hm := (param H).npos
  have hb := mul_nonneg hm.le (sq_nonneg ‖F.g y-(y-(x-F.g x))‖)
  have hs1 : ‖F.g x‖^2=2*F.f x := by
    apply le_antisymm (F.descent U.nn x)
    apply le_of_mul_le_mul_left _ (show 0<amp h e^2-1 by nlinarith only [hr])
    linarith only [hy,hu,hb,hv]
  have hs2 : F.g y=y-(x-F.g x) := by
    have hq : ‖F.g y-(y-(x-F.g x))‖^2≤0 := by
      apply le_of_mul_le_mul_left _ hm
      linarith only [hy,hu,hv,hs1,congrArg (fun q => amp h e^2*q) hs1]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hq (sq_nonneg _))))
  exact ⟨hs1,le_antisymm (F.descent U.nn y) (by rw [hs2];linarith only [hu,hs1,hb])⟩

end Relative.Saturated
end PL01.Family
