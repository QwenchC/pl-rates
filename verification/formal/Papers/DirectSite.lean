import Papers.CardOfPattern
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Direct
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {H : Interior p ℓ}

lemma unscale (H : Interior p ℓ) (ha : Shift α)
    (A : Card (param (ha.inside H)) z v P (adjusted α h)) :
    Card (param H) z v ((1-α)*P) h := by
  have hb := ha.gap
  have hh := ha.right_sub (h:=h)
  have hp := A.proj
  have hs := A.span
  rw [ha.tangent_div H] at hp
  rw [ha.advance_div H,ha.scaled_angle H] at hs
  refine ⟨A.base,A.later,(ha.scaled_angle H _ _).symm.trans_lt A.half,
    mul_pos hb A.pos,?_,?_,?_⟩
  · rw [hp,mul_div_cancel₀ _ hb.ne']
  · rw [hs] at hh
    field_simp at hh
    linarith only [hh]
  have ht := mul_pos hb (sub_pos.mpr A.moves)
  rwa [hh,sub_pos] at ht

structure Site (H : Interior p ℓ) (e z h : ℝ) : Prop where
  base : 0≤z
  step : 1<h
  span : offset p ℓ e h=critical (familyAt H e h) z

def endAt (H : Interior p ℓ) (e z h : ℝ) := root (familyAt H e h) z

namespace Site
variable (S : Site H e z h) (he : 0≤e) (he' : e<1)
include S he he'

lemma data :
    Card (param H) z (endAt H e z h)
      (ratio (param H) z (endAt H e z h)-h*e) h ∧
    amplitude p ℓ h e=ratio (param H) z (endAt H e z h) := by
  have ha := delay_shift H he he' S.step.le
  obtain ⟨hu,hv⟩ := span_data H he he' S.step.le S.base S.span
  have A := endpoint (familyAt H e h) S.base
  have hs : 1+critical (familyAt H e h) z=adjusted (delay p ℓ e h) h := by
    rw [← S.span,offset,add_sub_cancel]
  have hr : rho (familyAt H e h) z=ratio (param H) z (endAt H e z h) := by
    rw [rho,endAt,familyAt_eq H ha,ha.scaled_ratio H]
  rw [hs,hr,familyAt_eq H ha] at A
  rw [hr] at hu hv
  refine ⟨?_,hu⟩
  have J := unscale H ha A
  rw [sub_mul,one_mul,← familyAt_eq H ha] at J
  rw [hv] at J
  exact J

lemma strict : test (param H) h e<1 := by
  rw [gap_eq H he he' S.step,S.span]
  exact critical_lt _ S.base

lemma spec :
    endAt H e z h ∈ Ioc z (root (param H) z) ∧
    bill (param H) z e (endAt H e z h)=0 ∧
    stepAt (param H) z (endAt H e z h)=h := by
  have J := (S.data he he').1
  have ht := (J.before_or_at (sub_le_self _ (mul_nonneg (zero_lt_one.trans S.step).le he))).1
  have hd : stepAt (param H) z (endAt H e z h)=h := by
    rw [stepAt,← J.proj]
    exact J.span.symm
  refine ⟨⟨J.later,ht⟩,?_,hd⟩
  rw [bill,hd,← J.proj]
  ring

lemma only (B : Site H e z k) : h=k := by
  obtain ⟨hx,hu,hv⟩ := S.spec he he'
  obtain ⟨hy,hw,hr⟩ := B.spec he he'
  rw [← hv,← hr,(bill_mono _ S.base he).injOn hx hy (hu.trans hw.symm)]

end Site

end Relative.Direct
end PL01.Family
