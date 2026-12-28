import Papers.ArcProjection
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
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {κ : Param} {P : ℝ}

lemma advance_der (κ : Param) (z v : ℝ) :
    HasDerivAt (advance κ z) (speed κ z v*cos (angle κ z v)/M z) v := by
  have := κ.ha
  have := κ.bpos
  have := Mpos z
  unfold advance
  by_cases hm : κ.m=0
  · simp only [ite_eq_left hm]
    convert (((ratio_der κ z v).pow 2).const_sub 1).div_const (2*κ.a*M z*M z) using 1 <;> try rfl
    rw [speed,angle_convex hm,ratio_convex hm,cos_arctan]
    change M z/M v*v/(κ.a*(κ.b+v^2))*(1/M v)/M z=_
    have := Mpos v
    norm_num
    field_simp
  simp only [ite_eq_right hm]
  convert ((((ratio_der κ z v).mul ((angle_der κ z v).cos.add
    ((hasDerivAt_id' v).mul (angle_der κ z v).sin))).div_const (M z)).sub_const 1).div_const
      κ.m using 1 <;> try rfl
  simp only [Pi.add_apply,Pi.mul_apply]
  unfold speed
  field_simp
  linear_combination -ratio κ z v*v*cos (angle κ z v)*κ.brel

lemma tangent_eq (κ : Param) (z v : ℝ) :
    tangent κ z v=height κ z v/(M z*sin (angle κ z v+arctan z)) := by
  unfold tangent height
  dsimp only
  split
  · rw [mul_div_assoc, mul_div_mul_left _ _ (Mpos _).ne']
    ring
  ring

structure Inside (κ : Param) (z v : ℝ) : Prop where
  base : 0 ≤ z
  later : z<v
  edge : v≤root κ z

namespace Inside
variable (U : Inside κ z v)
include U

lemma pos : 0<v := U.base.trans_lt U.later

lemma lead : 0<angle κ z v := by
  have R := angle_mono κ z U.later
  rw [angle_start] at R
  exact (arctan_nonneg.mpr U.base).trans_lt R

lemma half : angle κ z v < π/2 := by
  apply (angle_mono κ z).monotone U.edge |>.trans_lt
  rw [root_angle κ U.base]
  exact arctan_lt_pi_div_two _

lemma sin_pos : 0<sin (angle κ z v) :=
  Real.sin_pos_of_pos_of_lt_pi U.lead (by linarith only [U.half,pi_pos])

lemma cos_pos : 0<cos (angle κ z v) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith only [pi_pos,U.lead],U.half⟩

lemma st : 0<sin (angle κ z v+arctan z) :=
  Real.sin_pos_of_pos_of_lt_pi (add_pos_of_pos_of_nonneg U.lead (arctan_nonneg.mpr U.base))
    (by linarith only [U.half,arctan_lt_pi_div_two z])

lemma time_pos : 0<time κ z v :=
  div_pos (sub_pos.mpr (ratio_lt κ U.base U.later)) κ.ha

lemma before (hw : w ∈ Ioo z v) : Inside κ z w :=
  ⟨U.base,hw.1,hw.2.le.trans U.edge⟩

lemma increase {f g : ℝ → ℝ} (der : ∀ w, HasDerivAt f (g w) w)
    (pos : ∀ w, Inside κ z w → 0<g w) : f z < f v := by
  have H : StrictMonoOn f (Icc z v) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun w _ => (der w).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro w hw
    rw [(der w).deriv]
    exact pos w (U.before hw)
  exact H (left_mem_Icc.mpr U.later.le) (right_mem_Icc.mpr U.later.le) U.later

lemma height_pos : 0<height κ z v := by
  rw [← height_start κ z]
  exact U.increase (height_der κ z) fun w B => mul_pos (speed_pos κ z B.pos) B.sin_pos

lemma proj_pos : 0<tangent κ z v := by
  rw [tangent_eq]
  exact div_pos U.height_pos (mul_pos (Mpos _) U.st)

end Inside

end Relative.Direct
end PL01.Family
