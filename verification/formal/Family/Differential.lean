import Family.Sign
/-! Local derivatives of both critical coordinates. The convex case is evaluated
directly to avoid divisions by the curvature. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {z v : ℝ}

def Xcrit (κ : Param) (z v : ℝ) := z*(v+κ.m*z)-κ.n
def Ycrit (κ : Param) (z : ℝ) := 1+1/κ.a+z^2
def denom (κ : Param) (z v : ℝ) := (κ.b+v^2)*(κ.b+z^2)*(1+z^2)*den κ z v
def weight (κ : Param) (z v : ℝ) := S κ z v/denom κ z v/Fv κ z v
def sigma (κ : Param) (z : ℝ) := weight κ z (root κ z)
def rho' (κ : Param) (z : ℝ) := rho κ z * Xcrit κ z (root κ z) * sigma κ z
def critical' (κ : Param) (z : ℝ) := critK κ z*Ycrit κ z*sigma κ z

lemma Xcrit_eq (κ : Param) (z : ℝ) :
    Xcrit κ z (root κ z) = κ.n*(z*tau κ z-1) := by
  rw [Xcrit,tau]
  linear_combination -z * target_mul κ z (root κ z)

lemma Ycrit_pos (κ : Param) (z : ℝ) : 0 < Ycrit κ z := by
  have := κ.ha
  unfold Ycrit
  positivity
lemma sigma_pos (κ : Param) (hz : 0 ≤ z) : 0 < sigma κ z := by
  have hb := κ.bpos
  have h := den_pos κ z (root κ z)
  exact div_pos (div_pos (S_pos κ hz) (by unfold denom;positivity)) (Fv_pos κ hz)
lemma critical'_pos (κ : Param) (hz : 0 ≤ z) : 0 < critical' κ z :=
  mul_pos (mul_pos (critK_pos κ _) (Ycrit_pos κ _)) (sigma_pos κ hz)

set_option maxHeartbeats 1600000 in
lemma radial_id (κ : Param) (h : 0 < Fv κ z v) :
    z/(κ.b+z^2)-v/(κ.b+v^2)*(-Fz κ z v/Fv κ z v) = Xcrit κ z v*weight κ z v := by
  have hb := κ.bpos
  have hd := den_pos κ z v
  have ha := κ.ha
  suffices z/(κ.b+z^2)*Fv κ z v + v/(κ.b+v^2)*Fz κ z v =
      Xcrit κ z v*S κ z v/denom κ z v by
    rw [weight,← mul_div_assoc (Xcrit κ z v),← mul_div_assoc (Xcrit κ z v),← this]
    field_simp
    ring
  unfold Fv Fz num S denom Xcrit
  field_simp
  unfold Param.b den Param.A Param.n
  field_simp
  ring

set_option maxHeartbeats 2400000 in
lemma critical_id (κ : Param) (h : 0 < Fv κ z v) :
    Xcrit κ z v*weight κ z v + (v+κ.m*z)/den κ z v*(κ.m+(-Fz κ z v/Fv κ z v))-
      z/(1+z^2) = κ.m*Ycrit κ z*weight κ z v := by
  have hb := κ.bpos
  have hd := den_pos κ z v
  have ha := κ.ha
  suffices Xcrit κ z v*(S κ z v/denom κ z v) +
      (v+κ.m*z)/den κ z v*(κ.m*Fv κ z v-Fz κ z v)-z/(1+z^2)*Fv κ z v =
      κ.m*Ycrit κ z*(S κ z v/denom κ z v) by
    apply mul_right_cancel₀ h.ne'
    rw [weight]
    calc
      _ = Xcrit κ z v*(S κ z v/denom κ z v) +
          (v+κ.m*z)/den κ z v*(κ.m*Fv κ z v-Fz κ z v)-z/(1+z^2)*Fv κ z v := by
        field_simp
        ring
      _ = _ := by rw [this,mul_assoc (κ.m*Ycrit κ z),div_mul_cancel₀ _ h.ne']
  unfold Fv Fz num S denom Xcrit Ycrit
  field_simp
  unfold Param.b den Param.A Param.n
  field_simp
  ring
def dz (κ : Param) (z v : ℝ) := -z/(κ.a*(1+z^2)^2)+v/(1+v^2)
def dv (κ : Param) (z v : ℝ) := (v/κ.a+z*(1+v^2)-2*v*(z*v-1))/(1+v^2)^2

lemma convex_id (hm : κ.m=0) (h : 0 < Fv κ z v) :
    dz κ z v+dv κ z v*(-Fz κ z v/Fv κ z v)=Ycrit κ z*weight κ z v := by
  have ha := κ.ha
  suffices dz κ z v*Fv κ z v-dv κ z v*Fz κ z v=Ycrit κ z*S κ z v/denom κ z v by
    rw [weight,← mul_div_assoc (Ycrit κ z),← mul_div_assoc (Ycrit κ z),← this]
    field_simp
    ring
  unfold Fv Fz num S denom Ycrit dz dv den Param.n
  rw [(Param.zero_m hm).1,hm]
  simp only [zero_mul,add_zero,sub_zero,one_pow,mul_zero]
  field_simp
  ring

#print axioms critical_id
end PL01.Family
