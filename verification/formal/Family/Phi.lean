import Family.Implicit
import Family.Repeat
/-! The regularized angle equation and its two partial derivatives. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family

def target (κ : Param) (z v : ℝ) := (v+κ.m*z)/κ.n
def den (κ : Param) (z v : ℝ) := κ.n^2+(v+κ.m*z)^2
def F (κ : Param) (z v : ℝ) :=
  if κ.m=0 then (J v-J z)/(2*κ.a)-(v+z)/(1+v^2)
  else (angle κ z v-arctan (target κ z v))/κ.m
def num (κ : Param) (z v : ℝ) :=
  (1+1/κ.a)*v^2+2*κ.b*v*z+κ.b*κ.m*z^2-κ.b*κ.n
def Fv (κ : Param) (z v : ℝ) := num κ z v / ((κ.b+v^2)*den κ z v)
def Fz (κ : Param) (z v : ℝ) := -z^2/(κ.a*(1+z^2)*(κ.b+z^2))-κ.n/den κ z v

variable {κ : Param} {z v : ℝ}

lemma den_pos (κ : Param) (z v : ℝ) : 0 < den κ z v :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos κ.npos) (sq_nonneg _)

lemma target_sq (κ : Param) (z v : ℝ) :
    κ.n^2*(1+(target κ z v)^2) = den κ z v := by
  have := κ.npos
  rw [target,den];field_simp

lemma Fv_eq (hm : κ.m ≠ 0) (z v : ℝ) :
    Fv κ z v = (κ.b/(κ.b+v^2)-κ.n/den κ z v)/κ.m := by
  have hb := κ.bpos
  have hd := den_pos κ z v
  have ha := κ.ha
  unfold Fv num
  field_simp
  unfold den Param.n
  linear_combination -(v^2)*κ.brel

lemma Fz_eq (hm : κ.m ≠ 0) (z v : ℝ) :
    Fz κ z v = (1/(1+z^2)-κ.b/(κ.b+z^2)-κ.m*κ.n/den κ z v)/κ.m := by
  have hb := κ.bpos
  have hd := den_pos κ z v
  have ha := κ.ha
  unfold Fz
  field_simp
  linear_combination z^2*den κ z v * κ.brel

lemma atan_K_der (κ : Param) (v : ℝ) :
    HasDerivAt (fun x => κ.K*arctan (x/κ.K)) (κ.b/(κ.b+v^2)) v := by
  have hk := κ.Kpos
  convert (((hasDerivAt_id' v).div_const (κ.K)).arctan.const_mul (κ.K)) using 1 <;> try rfl
  rw [← κ.Ksq]
  field_simp
lemma target_der (κ : Param) (z v : ℝ) :
    HasDerivAt (fun x => arctan (target κ z x)) (κ.n/den κ z v) v := by
  have hn := κ.npos
  convert ((((hasDerivAt_id' v).add_const (κ.m*z)).div_const κ.n).arctan) using 1 <;> try rfl
  rw [← target_sq]
  unfold target
  field_simp

lemma target_der_z (κ : Param) (z v : ℝ) :
    HasDerivAt (fun x => arctan (target κ x v)) (κ.m*κ.n/den κ z v) z := by
  have hn := κ.npos
  convert (((((hasDerivAt_id' z).const_mul κ.m).const_add v).div_const κ.n).arctan) using 1 <;> try rfl
  rw [← target_sq]
  unfold target
  field_simp

lemma F_v (κ : Param) (z v : ℝ) : HasDerivAt (F κ z) (Fv κ z v) v := by
  by_cases hm : κ.m=0
  · have ha := κ.ha
    have h1 := ((J_der v).sub_const (J z)).div_const (2*κ.a)
    have h2 := ((hasDerivAt_id' v).add_const z).div (((hasDerivAt_id' v).pow 2).const_add 1)
      (by simp only [Pi.pow_apply];positivity)
    convert h1.sub h2 using 1 <;> try rfl
    · ext y;simp [F,hm]
    · simp only [Fv,num,den,Param.n,(Param.zero_m hm).1,hm,Pi.pow_apply]
      simp only [zero_mul,mul_zero,sub_zero,add_zero,one_pow]
      field_simp
      ring
  convert ((angle_der κ z v).sub (target_der κ z v)).div_const κ.m using 1 <;> try rfl
  · ext y;simp [F,hm]
  · exact Fv_eq hm _ _

lemma F_z (κ : Param) (z v : ℝ) :
    HasDerivAt (fun y => F κ y v) (Fz κ z v) z := by
  by_cases hm : κ.m=0
  · have ha := κ.ha
    have h1 := ((J_der z).const_sub (J v)).div_const (2*κ.a)
    have h2 := ((hasDerivAt_id' z).const_add v).div_const (1+v^2)
    convert h1.sub h2 using 1 <;> try rfl
    · ext y;simp [F,hm]
    · simp only [Fz,den,Param.n,(Param.zero_m hm).1,hm,zero_mul,sub_zero,add_zero,one_pow]
      field_simp
  have h := ((Real.hasDerivAt_arctan z).add ((atan_K_der κ z).const_sub
    (κ.K*arctan (v/κ.K)))).sub (target_der_z κ z v)
  convert h.div_const κ.m using 1 <;> try rfl
  · ext y
    simp only [F,ite_eq_right hm,angle,Pi.sub_apply,Pi.add_apply]
    ring
  · rw [Fz_eq hm]
    ring

lemma Fz_neg (κ : Param) (z v : ℝ) : Fz κ z v < 0 := by
  have ha := κ.ha
  have hb := κ.bpos
  exact sub_neg.mpr (lt_of_le_of_lt
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z)) (by positivity))
    (div_pos κ.npos (den_pos κ z v)))

lemma F_anti (κ : Param) (v : ℝ) : StrictAnti (fun z => F κ z v) := by
  apply strictAnti_of_deriv_neg
  intro z
  rw [(F_z κ z v).deriv]
  exact Fz_neg κ z v

lemma F_cont (κ : Param) (z : ℝ) : Continuous (F κ z) :=
  continuous_iff_continuousAt.mpr (fun v => (F_v κ z v).continuousAt)
lemma F_cont_z (κ : Param) (v : ℝ) : Continuous (fun z => F κ z v) :=
  continuous_iff_continuousAt.mpr (fun z => (F_z κ z v).continuousAt)
lemma Fv_cont (κ : Param) : Continuous (fun z : ℝ × ℝ => Fv κ z.1 z.2) := by
  have hb := κ.bpos
  unfold Fv num
  exact Continuous.div (by fun_prop) (by unfold den;fun_prop)
    (fun z => (mul_pos (by positivity) (den_pos κ _ _)).ne')

lemma Param.K_gt (hm : 0 < κ.m) : 1 < κ.K := by
  have hb : 1 < κ.b := by rw [Param.b,lt_div_iff₀ κ.ha,one_mul,Param.A];linarith
  nlinarith only [κ.Ksq,κ.Kpos,hb]
lemma Param.K_lt (hm : κ.m < 0) : κ.K < 1 := by
  have hb : κ.b < 1 := by rw [Param.b,div_lt_iff₀ κ.ha,one_mul,Param.A];linarith
  nlinarith only [κ.Ksq,hb]

end PL01.Family
