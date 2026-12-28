import Papers.RestoreTail
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

structure Orbit (κ κ' : Param) (b d r h e : ℝ) where
  L : Link κ κ' b
  C : Pattern κ' d r
  step : 1+b*d=h
  pay : (1-b)*r=h*e
  angle : cos C.sumAng=e
  he : 0≤e
  he' : e<1
  hz : 0<C.z
  hd : 0<d
  le : b≤1

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)

def joint (i : ℕ) := b • O.C.basePt D i
def point (i : ℕ) := O.joint D i+O.C.gradAt D i
def grad (i : ℕ) := O.C.gradAt D i
def reading (i : ℕ) := O.grad D i-(e/r) • O.grad D (i+1)
def val (i : ℕ) := (r^2)^i*(1/(2*κ.a)+(M O.C.z)^2/2)
def tail (i : ℕ) := O.L.cut (O.C.cutTail D i)
def stream := O.L.restore (O.C.chain D)
lemma gnorm (i : ℕ) : ‖O.grad D i‖=M O.C.z*r^i := O.C.gnorm _ (pow_pos O.C.rpos _)
lemma size (i : ℕ) : ‖O.grad D (i+1)‖=r*‖O.grad D i‖ := by
  rw [O.gnorm,O.gnorm,pow_succ];ring
lemma price (i : ℕ) : (r^i)^2/(2*κ.a)+‖O.grad D i‖^2/2=O.val i := by
  rw [O.gnorm,val,← pow_mul,← pow_mul, Nat.mul_comm i 2,pow_mul];ring
lemma positive (i : ℕ) : 0<O.val i := by
  unfold val
  have ha := κ.ha
  have hr := O.C.rpos
  positivity

lemma cost (i : ℕ) : O.val i=(r^2)^i*O.val 0 := by simp [val]
lemma next (i : ℕ) : O.point D (i+1)=O.point D i-h • O.reading D i := by
  have hv := O.C.step_relation D i
  unfold Pattern.iteratePt at hv
  have hj : O.C.basePt D (i+1)=O.C.basePt D i-d • O.grad D i-O.grad D (i+1) := by
    unfold grad
    rw [eq_sub_iff_add_eq.mpr hv.symm]
    module
  have hr : h*(e/r)=1-b := by rw [← mul_div_assoc,← O.pay,mul_div_cancel_right₀ _ O.C.rpos.ne']
  change b • O.C.basePt D (i+1)+O.grad D (i+1) =
    b • O.C.basePt D i+O.grad D i-h • (O.grad D i-(e/r) • O.grad D (i+1))
  rw [hj,smul_sub h,smul_smul h,hr]
  conv_rhs => rhs; lhs; lhs; rw [← O.step]
  module

lemma dot (i : ℕ) : ⟪O.grad D (i+1),O.grad D i⟫=r*e*‖O.grad D i‖^2 := by
  unfold grad
  rw [Return.adj,O.angle]
lemma orth (i : ℕ) : ⟪O.grad D (i+1),O.reading D i⟫=0 := by
  have hr := O.C.rpos
  rw [reading,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,O.dot,O.size]
  field_simp;ring
lemma error (i : ℕ) : ‖O.reading D i-O.grad D i‖=e*‖O.grad D i‖ := by
  have hr := O.C.rpos
  rw [reading,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg O.he hr.le),O.size,← mul_assoc,div_mul_cancel₀ _ hr.ne']
lemma speed (i : ℕ) : ‖O.reading D i‖^2=(1-e^2)*‖O.grad D i‖^2 := by
  have hv := O.error D i
  have ho := O.orth D i
  have hp : ⟪O.reading D i,O.grad D i⟫= ‖O.reading D i‖^2 := by
    rw [← real_inner_self_eq_norm_sq,real_inner_comm (O.grad D i) _]
    conv_lhs => lhs;rw [show O.grad D i=O.reading D i+(e/r) • O.grad D (i+1) by
      rw [reading,sub_add_cancel]]
    rw [inner_add_left,real_inner_smul_left,ho,mul_zero,add_zero]
  nlinarith only [norm_sub_sq_real (O.reading D i) (O.grad D i),
    congrArg (fun x => x^2) hv,hp]

end Orbit

end Relative.ScalePath
end PL01.Family
