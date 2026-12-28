import PL01.Root
/-! The radial factor and the critical-step parametrization. d denotes h-1. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01

def radius (a z : ℝ) := √(b a+z^2)
def ratio (a z v : ℝ) := radius a z / radius a v
def rho (a z : ℝ) := ratio a z (root a z)
def critical (a z : ℝ) := rho a z * M (2*root a z+z)/ M z - 2

variable {a z v : ℝ}

lemma root_angle (ha : 0 < a) (hz : 0 ≤ z) :
    angle a z (root a z) = arctan (2*root a z+z) := sub_eq_zero.mp (root_eq ha hz)

lemma radius_pos (ha : 0 < a) (z : ℝ) : 0 < radius a z :=
  sqrt_pos.mpr (add_pos_of_pos_of_nonneg (bpos ha) (sq_nonneg z))
lemma radius_sq (ha : 0 < a) (z : ℝ) : radius a z ^ 2 = b a+z^2 :=
  sq_sqrt (add_nonneg (bpos ha).le (sq_nonneg z))
lemma radius_der (ha : 0 < a) (z : ℝ) :
    HasDerivAt (radius a) (radius a z*(z/(b a+z^2))) z := by
  have hr := radius_pos ha z
  have hb := bpos ha
  have h := (((hasDerivAt_id' z).pow 2).const_add (b a)).sqrt (by simp only [Pi.pow_apply];positivity)
  convert h using 1 <;> try rfl
  change radius a z*(z/(b a+z^2)) = (↑(2:ℕ)*z^(2-1)*1)/(2*radius a z)
  rw [← radius_sq ha]
  norm_num
  field_simp

lemma Mder (z : ℝ) : HasDerivAt M (M z*(z/(1+z^2))) z := by
  have hm := Mpos z
  have h := (((hasDerivAt_id' z).pow 2).const_add (1:ℝ)).sqrt (by simp only [Pi.pow_apply];positivity)
  convert h using 1 <;> try rfl
  change M z*(z/(1+z^2)) = (↑(2:ℕ)*z^(2-1)*1)/(2*M z)
  rw [← Msq]
  norm_num
  field_simp

lemma ratio_pos (ha : 0 < a) (z v : ℝ) : 0 < ratio a z v :=
  div_pos (radius_pos ha _) (radius_pos ha _)
lemma ratio_lt (ha : 0 < a) (hz : 0 ≤ z) (hv : z < v) : ratio a z v < 1 := by
  rw [ratio,div_lt_one (radius_pos ha _)]
  apply (sq_lt_sq₀ (radius_pos ha _).le (radius_pos ha _).le).mp
  rw [radius_sq ha,radius_sq ha]
  exact add_lt_add_right ((sq_lt_sq₀ hz (hz.trans_lt hv).le).mpr hv) _

lemma ratio_sq (ha : 0 < a) (z v : ℝ) : ratio a z v ^ 2 = (b a+z^2)/(b a+v^2) := by
  rw [ratio,div_pow,radius_sq ha,radius_sq ha]
lemma ratio_circle (ha : 0 < a) (z v : ℝ) :
    A a+a*z^2 = (A a+a*v^2)*(ratio a z v)^2 := by
  have hb := bpos ha
  have hf : a*b a=A a := by rw [b,mul_div_cancel₀ _ ha.ne']
  rw [ratio_sq ha,← hf]
  field_simp

lemma ratio_der (ha : 0 < a) (z v : ℝ) : HasDerivAt (ratio a z)
    (-(ratio a z v)*(v/(b a+v^2))) v := by
  have hr := radius_pos ha v
  have hb := bpos ha
  convert (hasDerivAt_const v (radius a z)).div (radius_der ha v) hr.ne' using 1 <;> try rfl
  unfold ratio
  field_simp
  ring

lemma rho_pos (ha : 0 < a) (z : ℝ) : 0 < rho a z := ratio_pos ha _ _
lemma rho_lt (ha : 0 < a) (hz : 0 ≤ z) : rho a z < 1 := ratio_lt ha hz (root_gt ha hz)

lemma rho_cont (ha : 0 < a) : ContinuousOn (rho a) (Ici 0) := by
  have hc : Continuous (radius a) := by unfold radius;fun_prop
  exact hc.continuousOn.div (hc.comp_continuousOn (root_cont ha))
    (fun z _ => (radius_pos ha _).ne')

lemma critical_cont (ha : 0 < a) : ContinuousOn (critical a) (Ici 0) := by
  have hf := rho_cont ha
  have hg := root_cont ha
  have hm : Continuous M := by unfold M;fun_prop
  exact ((hf.mul (hm.comp_continuousOn ((continuousOn_const.mul hg).add continuousOn_id))).div
    hm.continuousOn (fun _ _ => (Mpos _).ne')).sub continuousOn_const

lemma critical_eq (a z : ℝ) : (2+critical a z)*M z = rho a z*M (2*root a z+z) := by
  rw [critical,add_sub_cancel,div_mul_cancel₀]
  exact (Mpos _).ne'

lemma critical_pattern (ha : 0 < a) (hz : 0 ≤ z)
    (hd : 0 ≤ critical a z) (hd' : critical a z ≤ 1) :
    Nonempty (Pattern a (critical a z) (rho a z)) := by
  refine ⟨⟨ha,hd,hd',z,root a z,rho a z,rho a z,0,hz,root_gt ha hz,rho_pos ha z,
    rho_lt ha hz,ratio_circle ha _ _,?_,rho_pos ha z,le_rfl,?_,?_,?_,?_,?_⟩⟩
  · rw [root_angle ha hz];exact arctan_lt_pi_div_two _
  · ring
  · ring
  · ring
  · rw [critical_eq,root_angle ha hz,cos_arctan]
    have hm := Mpos (2*root a z+z)
    change rho a z*M (2*root a z+z)*(1/M (2*root a z+z)) = _
    field_simp
    ring
  · rw [critical_eq,root_angle ha hz,sin_arctan]
    have hm := Mpos (2*root a z+z)
    change rho a z*M (2*root a z+z)*((2*root a z+z)/M (2*root a z+z)) = _
    field_simp

lemma critical_ne_one (ha : 0 < a) (hz : 0 ≤ z) : critical a z ≠ 1 := by
  intro h
  obtain ⟨C⟩ := critical_pattern ha hz (by linarith) h.le
  exact not_lt.mpr C.d_bound ((sq_lt_sq₀ C.rpos.le C.step).mpr (C.rlt.trans_eq h.symm))

end PL01
