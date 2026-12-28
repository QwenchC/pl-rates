import Papers.ReturnMap
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Return
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {F G : Smooth E} {x y : E} {c : ℝ} {V : ℕ → E} {R : E → E}

theorem Path.back (ha : Shift α) (U : Path G (adjusted α h) 0 r c V)
    (B : Back α F G R) : Path F h α r c (R ∘ V) := by
  have hb := ha.gap
  have L (i : ℕ) : ‖F.g (R (V (i+1)))‖=r*‖F.g (R (V i))‖ := by
    have h1 := U.lengths i
    rw [B.grad,B.grad,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hb,mul_left_comm r] at h1
    exact mul_left_cancel₀ hb.ne' h1
  refine ⟨?_,?_,?_,L,?_⟩
  · have h1 := U.start
    rw [B.cost] at h1
    exact lt_of_lt_of_le (pos_of_mul_pos_right h1 hb.le)
      (sub_le_self _ (mul_nonneg (div_nonneg ha.nn (by norm_num)) (sq_nonneg _)))
  · intro i
    have h1 := U.update i
    rw [zero_smul,add_zero,B.grad,smul_smul,adjusted,div_mul_cancel₀ _ hb.ne'] at h1
    simp only [Function.comp_apply]
    apply sub_eq_iff_eq_add.mp
    rw [B.pay,h1]
    conv_lhs => lhs;rw [← B.pay (V i)]
    module
  · intro i
    have h1 := U.value i
    rw [B.cost,B.cost,L,mul_pow r ‖F.g _‖,mul_left_comm (r^2)] at h1
    simp only [Function.comp_apply]
    linarith only [mul_left_cancel₀ hb.ne' h1]
  intro i
  have h1 := U.angle i
  rw [B.grad,B.grad,real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos hb,mul_pow] at h1
  simp only [Function.comp_apply]
  apply mul_left_cancel₀ (pow_pos hb 2).ne'
  linear_combination h1

omit [CompleteSpace E] in
lemma adj (A : Pattern κ d r) (X : Axes E) (i : ℕ) :
    ⟪A.gradAt X (i+1),A.gradAt X i⟫=r*cos A.sumAng*‖A.gradAt X i‖^2 := by
  let Y := A.basis X i
  have he : ⟪(A.nextAxes Y).e,Y.e⟫=cos A.sumAng := by
    rw [real_inner_comm]
    simp only [Pattern.nextAxes,Axes.flip,Axes.T,inner_neg_right,inner_add_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,Y.en,Y.eu]
    ring
  rw [show ‖A.gradAt X i‖=M A.z*r^i from A.gnorm _ (pow_pos A.rpos i)]
  rw [Pattern.gradAt,Pattern.gradAt,Pattern.g,Pattern.g,
    real_inner_smul_left,real_inner_smul_right,show ⟪(A.basis X (i+1)).e,(A.basis X i).e⟫=
      cos A.sumAng from he,pow_succ]
  ring

lemma launch (A : Pattern κ d r) :
    Admissible (A.model axes) κ.p κ.lower ∧
    Path (A.model axes) (1+d) 0 r (cos A.sumAng) (A.iteratePt axes) := by
  obtain ⟨k,hk,he⟩ := (A.chain axes).endpoint
  refine ⟨⟨(A.chain axes).trace.objective_pl,(A.chain axes).trace.objective_lower,
    (A.chain axes).trace.objective_nn,⟨k.1,(A.chain axes).trace.zero_at_end hk he⟩⟩,
    ?_,?_,?_,?_,?_⟩
  · rw [A.value]
    have := κ.ha
    positivity
  · intro i
    rw [zero_smul,add_zero,(A.hit _ _).1,A.step_relation]
  · intro i
    rw [A.value,A.value,pow_succ',mul_assoc]
  · intro i
    have L (j : ℕ) : ‖A.gradAt axes j‖=M A.z*r^j := A.gnorm _ (pow_pos A.rpos j)
    rw [(A.hit _ _).1,(A.hit _ _).1,L,L,pow_succ]
    ring
  intro i
  rw [(A.hit _ _).1,(A.hit _ _).1,adj]

theorem turns (H : Interior p ℓ) (ha : Shift α)
    (A : Pattern (param (ha.inside H)) (adjusted α h-1) r) :
    ∃ (F : Smooth Plane) (u : ℕ → Plane), Admissible F p ℓ ∧ Path F h α r (cos A.sumAng) u := by
  have K := launch A
  rw [param_p,param_lower,add_sub_cancel] at K
  obtain ⟨F,R,hF,B⟩ := lift_model H.valid ha K.1
  exact ⟨F,_,hF,K.2.back ha B⟩

end Relative.Return
end PL01.Family
