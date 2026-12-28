import Family.XCompare
/-! The endpoint of the strict improvement over all scalar quadratics. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

def test (κ : Param) (h e : ℝ) :=
  right h e+(h-1)*(κ.a-κ.m+κ.A*right h e)

namespace Shift
variable (C : Shift α) (H : Interior p ℓ)
include C H

lemma scaled_a : (param (C.inside H)).a=(1-α)*(param H).a := by
  change tilt α p / (1-tilt α p)=(1-α)*(p/(1-p))
  rw [div_eq_iff (sub_pos.mpr (C.upper_lt H.hp')).ne']
  have := sub_pos.mpr H.hp'
  have := C.den H.hp'.le
  unfold tilt
  field_simp
  ring
lemma scaled_m : (param (C.inside H)).m=(1-α)*(param H).m := by
  have h0 := H.hl'.trans H.hp'
  change -(tilt α ℓ) / (1-tilt α ℓ)=(1-α)*(-ℓ/(1-ℓ))
  rw [div_eq_iff (sub_pos.mpr (C.upper_lt h0)).ne']
  have := sub_pos.mpr h0
  have := C.den h0.le
  unfold tilt
  field_simp
  ring
lemma boundary_price (hc : adjusted α h-1=right h e) :
    quadPoly (param (C.inside H)) (right h e)=test (param H) h e := by
  have ht := C.right_sub (h:=h)
  rw [hc] at ht
  rw [quadPoly,B,Param.n,Param.A,C.scaled_m H,C.scaled_a H,test,Param.A]
  linear_combination ((param H).a-(param H).m+((param H).a+(param H).m)*right h e)*ht
end Shift

lemma boundary_high (H : Interior p ℓ) (hh : 1<h) (he : 0≤e)
    (ht : 1≤test (param H) h e) : factorSq p ℓ h e=(bench p h e)^2 := by
  let r := right h e
  let a := h*e/r
  have hr : 0<r := right_pos hh he
  have C : Shift a :=
    ⟨div_nonneg (mul_nonneg (zero_lt_one.trans hh).le he) hr.le,
     (div_lt_one hr).mpr (by unfold r right;linarith only [hh])⟩
  have hd : a*r=h*e := div_mul_cancel₀ _ hr.ne'
  have hx : adjusted a h-1=r := by
    apply mul_left_cancel₀ C.gap.ne'
    rw [C.right_sub,sub_mul,hd]
    unfold r right
    ring
  let K := C.inside H
  have hi : boundary (param K) ≤ r := by
    apply ((poly_mono (param K)).le_iff_le (boundary_pos _).le hr.le).mp
    rw [boundary_eq,C.boundary_price H hx]
    exact ht
  have hm : 1+boundary (param K)≤adjusted a h := by linarith only [hi,hx]
  have hp := zero_lt_one.trans (C.hgt hh)
  have hg : price p ℓ h a=r^2 := by
    rw [price,rate_interior K hp,factor_high _ (by linarith only [hm]),hx]
  have hb : weighted p ℓ h a=(h*e)^2 := by rw [weighted,hg,← mul_pow,hd]
  exact C.exact_bench H.valid hh he hb (gap_other K hp (.inr hm)).symm

lemma boundary_low (H : Interior p ℓ) (hh : 1<h) (he : 0≤e)
    (ht : test (param H) h e<1) : (bench p h e)^2<factorSq p ℓ h e := by
  obtain ⟨a,C,hb⟩ := effective H.valid hh he
  let K := C.inside H
  have h0 := C.hgt hh
  apply C.strict_bench H.valid hh he hb
  apply strict_gap K h0
  by_contra! hn
  have hg : price p ℓ h a=(adjusted a h-1)^2 := by
    rw [price,rate_interior K (zero_lt_one.trans h0),factor_high _ (by linarith only [hn])]
  have hd := C.amplitude hh he hb (sub_nonneg.mpr h0.le) hg
  have hx : adjusted a h-1=right h e := by
    unfold right
    linarith only [hd,C.right_sub (h:=h)]
  have hy : boundary (param K) ≤ right h e := by linarith only [hx,hn]
  have hz := (poly_mono (param K)).monotoneOn (boundary_pos _).le (right_pos hh he).le hy
  rw [boundary_eq,C.boundary_price H hx] at hz
  exact ht.not_ge hz
end Relative
end PL01.Family
