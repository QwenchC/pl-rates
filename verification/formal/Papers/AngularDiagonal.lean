import Papers.Alternating
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Angular
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {ξ δ c : ℝ}

open _root_.PL01.Family.Balanced

lemma diag_hit (H : Valid p ℓ) (hd : 0<δ) {q : ℝ} (hp : p≤q) (hq : q≤1)
    (ha : 1-h-rad ξ δ h= -r) (hb : 1-(h-rad ξ δ h)*q=r) (hr : 0<r)
    (hc : costAt p ℓ ξ δ h=r^2) : Attain p ℓ ξ δ h := by
  let α := rad ξ δ h/r
  have hu : α*r=rad ξ δ h := div_mul_cancel₀ _ hr.ne'
  have hx := H.hp.trans_le hp
  obtain ⟨V,U⟩ := alternating hx hq hr.le hu ha hb (target_between hd ξ h)
  have A := adm hx hq (H.hl'.trans hp)
  refine ⟨solution hx hq,V,⟨?_,A.lower,A.nn,A.attains⟩,U.start,fun i =>
    ⟨exact_path hd (div_nonneg (rad_nn ..) hr.le) hu U i,by rw [hc,U.value]⟩⟩
  intro x
  refine le_trans ?_ (A.pl x)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp zero_le_two) (A.nn _)

lemma unit_hit (H : Valid p ℓ) (hd : 0<δ) (hs : 1≤rad ξ δ 1 ∨ p=1) :
    Attain p ℓ ξ δ 1 := by
  refine diag_hit H hd H.hp' le_rfl (by ring) (by ring) (rad_pos hd _ 1) ?_
  rw [costAt,cost,ite_eq_left zero_lt_one,div_one]
  rcases le_total 1 (rad ξ δ 1) with g|g
  · rw [uncontrolled H g,amp,sub_self,abs_zero,abs_one,one_mul,zero_add]
  have hs' : 1≤rad ξ δ 1 ∨ p=1 := hs
  rcases hs' with j|j
  · rw [uncontrolled H j,amp,sub_self,abs_zero,abs_one,one_mul,zero_add]
  rw [small_eq H zero_le_one le_rfl (rad_nn ..) g,left,j]
  ring

lemma root_diagonal (H : Valid p ℓ) (hg : rad ξ δ 1<1) (hp : p<1) :
    ∃ h>1,(1+p)*h+(1-p)*rad ξ δ h=2 := by
  let f (x : ℝ) := (1+p)*x+(1-p)*rad ξ δ x
  have hc : Continuous f := by unfold f rad;fun_prop
  have ha : f 1<2 := by
    unfold f
    linarith only [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hg)]
  have hb : 2≤f 2 := by
    unfold f
    linarith only [H.hp,mul_nonneg (sub_nonneg.mpr hp.le) (rad_nn ξ δ 2)]
  obtain ⟨h,hh,hi⟩ := intermediate_value_Icc one_le_two hc.continuousOn ⟨ha.le,hb⟩
  exact ⟨h,hh.1.lt_of_ne (by intro he;subst h;exact ha.ne hi),hi⟩

lemma edge_hit (H : Valid p ℓ) (hi : ¬Interior p ℓ) (hd : 0<δ)
    (hg : rad ξ δ 1<1) (hp : p<1) : ∃ h, Attain p ℓ ξ δ h := by
  obtain ⟨h,hh,he⟩ := root_diagonal H hg hp
  let r := h-1+rad ξ δ h
  have hr : 0<r := add_pos (sub_pos.mpr hh) (rad_pos hd _ _)
  refine ⟨h,diag_hit H hd le_rfl H.hp' (by unfold r;ring)
    (by unfold r;linarith only [he]) hr ?_⟩
  have hx := zero_lt_one.trans hh
  have hd' := rad_nn ξ δ h
  rw [costAt,cost,ite_eq_left hx,strong_eq H hi hh (div_nonneg hd' hx.le),
    bench,left,right,mul_div_cancel₀ _ hx.ne',mul_sub,mul_one,mul_div_cancel₀ _ hx.ne']
  rw [max_eq_right (by linarith only [he])]

end Relative.Angular
end PL01.Family
