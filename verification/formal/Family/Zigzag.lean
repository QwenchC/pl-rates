import Family.LineSupport
/-! The stationary worst-case pattern has orthogonal successive gradients. -/
open Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace PL01.Family
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : Param} {d r p ℓ : ℝ}
def canonical (κ : Param) {z : ℝ} (hz : 0 ≤ z) : Pattern κ (critical κ z) (rho κ z) := by
  have hd := (critical_pos κ hz).le
  have hd' := (critical_lt_one κ hz).le
  have ha := κ.ha
  have hM := Mpos (tau κ z)
  have hm := Mpos z
  have hv := Mpos (root κ z)
  refine ⟨ha,hd,hd',z,root κ z,rho κ z,rho κ z,0,hz,root_gt κ hz,rho_pos κ z,
    rho_lt κ hz,ratio_circle κ _ _,?_,rho_pos κ z,le_rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [root_angle κ hz];exact arctan_lt_pi_div_two _
  · ring
  · ring
  · ring
  · rw [critical_mul,root_angle κ hz,cos_arctan]
    change κ.n*rho κ z*M (tau κ z)*(1/M (tau κ z)) = _
    field_simp
    unfold Param.n
    ring
  · rw [critical_mul,root_angle κ hz,sin_arctan]
    change κ.n*rho κ z*M (tau κ z)*(tau κ z/M (tau κ z)) = _
    field_simp
    unfold tau
    linear_combination rho κ z * target_mul κ z (root κ z)
  · intro h
    rw [critical,ite_eq_left h,rho_convex h,cos_arctan,sin_arctan,convexD]
    change -(1-(M z/M (root κ z))^2)/(2*κ.a*M z) + _ =
      -(M z/M (root κ z))*(1/M (root κ z))+z*(M z/M (root κ z))*(root κ z/M (root κ z))
    rw [← Msq z,← Msq (root κ z)]
    field_simp
    ring
  · intro h
    have hh := root_eq κ hz
    rw [F,ite_eq_left h,sub_eq_zero] at hh
    rw [rho_convex h,sin_arctan,cos_arctan,mul_div_assoc,hh]
    change _ = M z/M (root κ z)*(root κ z/M (root κ z))+z*(M z/M (root κ z))*(1/M (root κ z))
    rw [← Msq (root κ z)]
    field_simp


def zig (κ : Param) := canonical κ (star_spec κ).1.le

lemma zig_cos (κ : Param) : cos (zig κ).sumAng = 0 := by
  change cos (angle κ (starZ κ) (root κ (starZ κ))+arctan (starZ κ)) = 0
  rw [root_angle κ (star_spec κ).1.le,cos_add,cos_arctan,cos_arctan,sin_arctan,sin_arctan]
  rw [sub_eq_zero,div_mul_div_comm,div_mul_div_comm,mul_comm (tau κ (starZ κ)) (starZ κ),star_product,one_mul]

namespace Pattern
variable (C : Pattern κ d r) (D : Axes E)
lemma ortho (hc : cos C.sumAng=0) (i : ℕ) : ⟪C.gradAt D (i+1),C.gradAt D i⟫=0 := by
  let F := C.basis D i
  have he : ⟪(C.nextAxes F).e,F.e⟫=0 := by
    rw [real_inner_comm]
    simp only [nextAxes,Axes.flip,Axes.T,inner_neg_right,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,F.en,F.eu,hc]
    ring
  rw [gradAt,gradAt,basis,g,g,real_inner_smul_left,real_inner_smul_right,he,mul_zero,mul_zero]
lemma disp (i : ℕ) (h : ℝ) :
    C.iteratePt D i-h • C.gradAt D i-C.iteratePt D (i+1)=(1+d-h) • C.gradAt D i := by
  rw [← C.step_relation]
  module
lemma grad_norm_pos (i : ℕ) : 0 < ‖C.gradAt D i‖ := by
  rw [gradAt,C.gnorm _ (pow_pos C.rpos i)]
  exact mul_pos (Mpos _) (pow_pos C.rpos i)
variable [FiniteDimensional ℝ E] [CompleteSpace E]
lemma saddle_last (hc : cos C.sumAng=0) (i : ℕ) (h : ℝ) :
    (C.finite D (i+1)).f (C.iteratePt D (i+1))+
      κ.p/2*‖(1+d-h) • (C.finite D (i+1)).g (C.iteratePt D i)‖^2 ≤
    (C.finite D (i+1)).f (PL01.step (C.finite D (i+1)) h (C.iteratePt D i)) := by
  rw [PL01.step,(C.finite_hit D (Nat.le_succ i)).1]
  have hs := C.last_strong D (i+1) (C.iteratePt D i-h • C.gradAt D i)
  rwa [C.disp,real_inner_smul_right,C.ortho D hc,mul_zero,add_zero] at hs
end Pattern

structure Admissible [CompleteSpace E] (F : Smooth E) (p ℓ : ℝ) : Prop where
  pl : PL F p
  lower : Strong F ℓ
  nn : ∀ x, 0 ≤ F.f x
  attains : ∃ u, F.f u=0

def Saddle (p ℓ H Q : ℝ) : Prop :=
  ∃ (F : Smooth Plane) (x : Plane), Admissible F p ℓ ∧ 0 < F.f x ∧
    F.f (step F H x) = Q*F.f x ∧
    ∀ h : ℝ, Q*F.f x + p/2*‖(H-h) • F.g x‖^2 ≤ F.f (step F h x)

lemma interior_saddle (κ : Param) : Saddle κ.p κ.lower (starStep κ) (rho κ (starZ κ)^2) := by
  let C := zig κ
  let D := C.cutTail axes 1
  refine ⟨C.finite axes 1,C.iteratePt axes 0,
    ⟨D.trace.objective_pl,D.trace.objective_lower,D.trace.objective_nn,
      ⟨D.endPt,D.trace.zero_at_end (k:=(D.endPt,0)) D.end_mem rfl⟩⟩,?_,?_,?_⟩
  · rw [(C.finite_hit axes (Nat.zero_le 1)).2]
    have ha := κ.ha
    positivity
  · simpa only [Function.iterate_one,pow_one,starStep] using C.finite_ratio axes 1
  · intro h
    have hh := C.saddle_last axes (zig_cos κ) 0 h
    rw [← C.finite_trajectory axes (le_refl 1),C.finite_ratio axes 1,pow_one] at hh
    exact hh

def optimum (p ℓ : ℝ) := rate p ℓ (bestStep p ℓ)

lemma optimum_interior (H : Interior p ℓ) :
    optimum p ℓ = rho (param H) (starZ (param H))^2 := by
  rw [optimum,rate_interior H (zero_lt_one.trans_le (bestStep_mem H.valid).1),bestStep,dite_eq_left H,
    starStep,factor_crit _ (star_spec _).1.le]

theorem saddle_interior (H : Interior p ℓ) : Saddle p ℓ (bestStep p ℓ) (optimum p ℓ) := by
  have h := interior_saddle (param H)
  rw [param_p,param_lower] at h
  rwa [optimum_interior H,bestStep,dite_eq_left H]

#print axioms saddle_interior
end PL01.Family
