import Family.AQuadrature
/-! Strict monotonicity and a global upper model for regularized speed. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp
namespace Arcs
open Module Submodule
variable {ι : Type*} [Fintype ι] {g : ι → E} {I J : Finset ι}
variable {a b c d r s t z : ℝ} {x y q : E} {U : ℝ → E} {Z : ℝ → ℝ}

omit [CompleteSpace E]

def scale (x : E) : ℝ := √(1+‖x‖^2)
def unit (x : E) : E := (scale x)⁻¹ • x

omit [InnerProductSpace ℝ E] in
lemma scale_sq (x : E) : (scale x)^2 = 1+‖x‖^2 := sq_sqrt (by positivity)
omit [InnerProductSpace ℝ E] in
lemma scale_lb (x : E) : 1 ≤ scale x := by
  nlinarith only [scale_sq x,show 0 ≤ scale x from sqrt_nonneg _,sq_nonneg ‖x‖]
omit [InnerProductSpace ℝ E] in
lemma scale_pos (x : E) : 0 < scale x := zero_lt_one.trans_le (scale_lb _)

lemma unit_bd (x : E) : ‖unit x‖ ≤ 1 := by
  rw [unit,norm_smul_of_nonneg (inv_nonneg.mpr (scale_pos _).le),inv_mul_le_iff₀ (scale_pos _)]
  nlinarith only [scale_sq x,scale_pos x]

lemma scale_unit (x : E) : scale x • unit x = x :=
  smul_inv_smul₀ (scale_pos _).ne' _

lemma unit_cont : Continuous (unit (E:=E)) := by
  apply Continuous.smul _ continuous_id
  exact Continuous.inv₀ (show Continuous (scale (E:=E)) by unfold scale;fun_prop)
    (fun _ => (scale_pos _).ne')

lemma scale_upper (x y : E) :
    scale (x+y) ≤ scale x + ⟪unit x,y⟫ + ‖y‖^2/2 := by
  have h := scale_sq (x+y)
  rw [norm_add_sq_real] at h
  apply le_of_mul_le_mul_left _ (scale_pos x)
  rw [unit,real_inner_smul_left,mul_add,mul_add,mul_inv_cancel_left₀ (scale_pos _).ne']
  linarith only [h,scale_sq x,sq_nonneg (scale (x+y)-scale x),
    mul_le_mul_of_nonneg_right (scale_lb x) (sq_nonneg ‖y‖)]

lemma unit_inner (x y : E) :
    2*⟪x-y,unit x-unit y⟫ =
    (scale x+scale y)*(‖unit x-unit y‖^2+((scale x)⁻¹-(scale y)⁻¹)^2) := by
  have hx := scale_pos x
  have hy := scale_pos y
  have fx : ‖x‖^2=(scale x)^2-1 := by linarith only [scale_sq x]
  have fy : ‖y‖^2=(scale y)^2-1 := by linarith only [scale_sq y]
  rw [unit,unit,inner_sub_left,inner_sub_right,inner_sub_right,norm_sub_sq_real,
    norm_smul_of_nonneg (by positivity),norm_smul_of_nonneg (by positivity),
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm x y,mul_pow,mul_pow,fx,fy]
  field_simp
  ring

lemma unit_short (x y : E) : ‖unit x-unit y‖ ≤ ‖x-y‖ := by
  have e := mul_le_mul_of_nonneg_right
    (add_le_add (scale_lb x) (scale_lb y)) (sq_nonneg ‖unit x-unit y‖)
  nlinarith only [e,unit_inner x y,real_inner_le_norm (x-y) (unit x-unit y),
    mul_nonneg (add_nonneg (scale_pos x).le (scale_pos y).le)
      (sq_nonneg ((scale x)⁻¹-(scale y)⁻¹)),norm_nonneg (x-y),norm_nonneg (unit x-unit y)]

lemma unit_strict (h : ⟪x-y,unit x-unit y⟫ ≤ 0) : x=y := by
  have e : ‖unit x-unit y‖^2+((scale x)⁻¹-(scale y)⁻¹)^2 ≤ 0 :=
    le_of_mul_le_mul_left (by rw [←unit_inner,mul_zero];linarith) (add_pos (scale_pos x) (scale_pos y))
  have e1 : unit x=unit y :=
    sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [e,sq_nonneg ((scale x)⁻¹-(scale y)⁻¹)]))
  have e2 : scale x=scale y := inv_injective (sub_eq_zero.mp
    (by nlinarith only [e,sq_nonneg ‖unit x-unit y‖]))
  calc
    x = scale x • unit x := (scale_unit _).symm
    _ = y := by rw [e1,e2,scale_unit]
