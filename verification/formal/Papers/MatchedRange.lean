import Papers.DirectSteps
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

def terminal (H : Interior p ℓ) (e z : ℝ) := endAt H e z (steps H e z)

lemma small_step (κ : Param) (hv : 0<v) (hl : v≤root κ 0) :
    stepAt κ 0 v - 1=lowD κ v := by
  by_cases hm : κ.m=0
  · have ha := κ.ha
    have hu := Mpos v
    rw [lowD_convex hm hv,stepAt]
    simp only [advance,tangent,ite_eq_left hm,Mzero,arctan_zero,add_zero,
      angle_convex hm,ratio_convex hm,cos_arctan,sin_arctan,show J 0=0 by simp [J],sub_zero]
    change 1+(1-(1/M v)^2)/(2*κ.a*1*1)-J v/(2*κ.a*(v/M v))*(1/M v)-1=_
    rw [J,← Msq v]
    field_simp
    ring
  have hs := low_sin κ hv hl
  apply mul_left_cancel₀ hm
  apply add_left_cancel (a:=(1:ℝ))
  rw [lowK_start κ hv,lowK_eq κ hv]
  simp only [stepAt,advance,tangent,ite_eq_right hm,Mzero,arctan_zero,add_zero]
  field_simp
  linear_combination ratio κ 0 v*v*sin_sq_add_cos_sq (angle κ 0 v)

variable (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
include he he'

theorem steps_continuous : ContinuousOn (steps H e) (Ici 0) := by
  let f : Ici (0:ℝ) → Ico (steps H e 0) (stop (param H) e) :=
    fun z => ⟨steps H e z, (steps_order H he he').monotoneOn (le_refl (0:ℝ)) z.property z.property,
      (steps_mem H he he' z.property).2⟩
  have h : Monotone f := fun x y hxy =>
    (steps_order H he he').monotoneOn x.property y.property (show x.val ≤ y.val from hxy)
  have g : Function.Surjective f := by
    intro x
    obtain ⟨z,hz,hz'⟩ := invert_steps H he he' x.property
    exact ⟨⟨z,hz⟩,Subtype.ext hz'⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (h.continuous_of_surjective g)

theorem matching (hz : 0≤z) :
    ∃! v : ℝ, v∈Ioc z (root (param H) z) ∧
      tangent (param H) z v+stepAt (param H) z v*e=ratio (param H) z v := by
  obtain ⟨hu,hv,_⟩ := (site H he he' hz).spec he he'
  exact ⟨_,⟨hu,sub_eq_zero.mp hv⟩,fun w hw =>
    (bill_mono _ hz he).injOn hw.1 hu ((sub_eq_zero.mpr hw.2).trans hv.symm)⟩

theorem long_formula (hh : h∈Ico (steps H e 0) (stop (param H) e)) :
    ∃! z : ℝ, 0≤z ∧ steps H e z=h ∧
      stepAt (param H) z (terminal H e z)=h ∧
      amplitude p ℓ h e=ratio (param H) z (terminal H e z) := by
  obtain ⟨z,hz,rfl⟩ := invert_steps H he he' hh
  have A := site H he he' hz
  exact ⟨z,⟨hz,rfl,(A.spec he he').2.2,(A.data he he').2⟩,
    fun y hy => (steps_order H he he').injOn hy.1 hz hy.2.1⟩

end Relative.Direct
end PL01.Family
