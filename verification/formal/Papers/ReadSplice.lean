import Papers.ArcCut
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
variable {p ℓ h k α β t e r s u v w η d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {F G : Smooth E} {x y : E}

namespace Lists
variable {l : List ℝ}

open Schedule
variable {a z : Knot E} {V : Set E} {b : E}

lemma before (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (hh : 0≤h)
    (hs : h≤ steps H e 0) : Short (param H) h := by
  have W := (site H he he' (le_refl 0)).spec he he'
  have h1 := small_step _ W.1.1 W.1.2
  have hl := (lowD_mono _).monotoneOn (Ioc_subset_Icc_self W.1)
    (right_mem_Icc.mpr (root_pos _ le_rfl).le) W.1.2
  rw [lowD_end] at hl
  exact ⟨hh,by linarith only [hs,h1,hl,W.2.2]⟩

omit [CompleteSpace E] in
lemma straight_move (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (hh : 0≤h) (ht : h≤1)
    (B : Patch (level (param H)) V b) (hx : a.t ∈ V) (hw : 0<a.w) :
    advanceTo (param H) (fan V) a h e (factorSq p ℓ h e) a.t := by
  let t := h*(1-e)
  have ht0 := mul_nonneg hh (sub_nonneg.mpr he'.le)
  have ht1 : t≤1 := (mul_le_of_le_one_right hh (sub_le_self _ he)).trans ht
  have hr : 0<1-(param H).p*t :=
    sub_pos.mpr ((mul_le_of_le_one_right (param H).pl_pos.le ht1).trans_lt (param H).pl_lt)
  have hr' : 1-(param H).p*t ≤ 1 :=
    sub_le_self _ (mul_nonneg (param H).pl_pos.le ht0)
  obtain ⟨K,T⟩ := Knot.straight B.sector (B.mem_fan hx) hw hr'
  refine ⟨a.endLine (param H) (1-(param H).p*t),K,rfl,mul_pos hr hw,T,?_,?_⟩
  · rw [← a.line_step,show a.pt-t • a.grad-(a.pt-h • a.grad)=(h*e) • a.grad by
      unfold t;module,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hh he),
      abs_of_nonneg hh]
  rw [Knot.value_eq (a.endLine _ _) _ (B.unit _ hx),Knot.value_eq a _ (B.unit _ hx),small_eq H.valid hh ht he he'.le]
  change ((1-(param H).p*t)*a.w)^2*_ = _
  rw [param_p]
  unfold left t
  ring

omit [CompleteSpace E] in
lemma read_arc (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
    (ht : (1+d)≤ steps H e 0) (hd : 0<d)
    (B : Patch (level (param H)) V b)
    (C : Pattern (param H) d r) (hz : C.z=0)
    (hx : a.t ∈ V) (hy : y ∈ V) (hw : 0<a.w)
    (hdot : ⟪a.t,y⟫=cos (angle (param H) C.z C.v))
    (hf : Forward V (a.t-cos (angle (param H) C.z C.v) • y)) :
    advanceTo (param H) (fan V) a (1+d) e (factorSq p ℓ (1+d) e) y := by
  obtain ⟨j,K,hj,hj',A,hd'⟩ := arc_only B C hz hx hy hw hdot hf
  subst y
  have R := full_short H he he' ht hd C hz
  have hh := lt_add_of_pos_right 1 hd
  have P' := R.poly hh he
  have h0 := (R.bounds hh he).2
  have hg := (as_card C hd).proj
  have hρ := radius_eq C
  rw [hz] at hg hρ
  rw [← hρ,← hg] at P'
  rw [← hρ] at h0
  rw [← sq_amplitude H.valid he]
  exact restore_line B hx hy hw A hj' hd' (zero_lt_one.trans hh) he
    (positive_amp H he he' hh.le) h0 P'

end Lists

end Relative.Saturated
end PL01.Family
