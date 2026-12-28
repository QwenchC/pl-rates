import Family.Comparison
/-! Scalar data and a curvature-dependent arc. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family

variable {κ : Param}

def J (v : ℝ) := arctan v - v/(1+v^2)
def angle (κ : Param) (z v : ℝ) :=
  arctan z + κ.K*(arctan (v/κ.K)-arctan (z/κ.K))

lemma Param.zero_m (hm : κ.m=0) : κ.b=1 ∧ κ.K=1 := by
  have h : κ.b = 1 := by rw [b,A,hm,add_zero,div_self κ.ha.ne']
  exact ⟨h,by rw [K,h,sqrt_one]⟩
lemma angle_convex (hm : κ.m=0) (z v : ℝ) : angle κ z v = arctan v := by
  rw [angle,(Param.zero_m hm).2,div_one,div_one,one_mul,add_sub_cancel]

lemma J_der (v : ℝ) : HasDerivAt J (2*v^2/(1+v^2)^2) v := by
  have h := (hasDerivAt_arctan v).sub ((hasDerivAt_id' v).div
    (((hasDerivAt_id' v).pow 2).const_add 1) (by simp only [Pi.pow_apply];positivity))
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma angle_mono (κ : Param) (z : ℝ) : StrictMono (angle κ z) := by
  intro x y hxy
  have h := κ.Kpos
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right
    (arctan_strictMono (div_lt_div_of_pos_right hxy h)) _) h) _

@[simp] lemma angle_start (κ : Param) (z : ℝ) : angle κ z z = arctan z := by simp [angle]

lemma angle_der (κ : Param) (z v : ℝ) :
    HasDerivAt (angle κ z) (κ.b/(κ.b+v^2)) v := by
  have hk := κ.Kpos
  have hb := κ.bpos
  have h := (((((hasDerivAt_id' v).div_const (κ.K)).arctan).sub_const
    (arctan (z/κ.K))).const_mul (κ.K)).const_add (arctan z)
  convert h using 1 <;> try rfl
  rw [← κ.Ksq]
  field_simp

/-- A scalar certificate. The actual length of the curved part is
w(1-ρ)/a, and the optional straight length is w Δ. -/
structure Pattern (κ : Param) (d r : ℝ) where
  pos : 0 < κ.a
  step : 0 ≤ d
  step' : d ≤ 1
  z : ℝ
  v : ℝ
  ρ : ℝ
  P : ℝ
  Δ : ℝ
  base : 0 ≤ z
  later : z < v
  ratio : 0 < ρ
  ratio' : ρ < 1
  circle : κ.A + κ.a*z^2 = (κ.A+κ.a*v^2)*ρ^2
  angle' : angle κ z v < π/2
  tangent : 0 < P
  extra : 0 ≤ Δ
  end₁ : r = P + Δ
  end₂ : ρ = r + κ.a*Δ
  flat : z*Δ = 0
  coord₁ : (1+κ.m*d)*M z*cos (angle κ z v) = ρ-κ.m*P
  coord₂ : (1+κ.m*d)*M z*sin (angle κ z v) = v*ρ+κ.m*(z*r)
  convex₁ : κ.m=0 → -(1-ρ^2)/(2*κ.a*M z)+d*M z =
    -P*cos (arctan v)+z*r*sin (arctan v)
  convex₂ : κ.m=0 → M z*(J v-J z)/(2*κ.a) =
    P*sin (arctan v)+z*r*cos (arctan v)

namespace Pattern
variable {d r w t : ℝ} (C : Pattern κ d r)

def time (w : ℝ) := (1-C.ρ)*w/κ.a
def length (w : ℝ) := C.time w + C.Δ*w
def B (w t : ℝ) := √((C.z*w)^2+κ.A*t*(2*w-κ.a*t))
def ang (w t : ℝ) := angle κ C.z (C.B w t / (w-κ.a*t))

include C in
lemma rpos : 0 < r := C.end₁.symm ▸ add_pos_of_pos_of_nonneg C.tangent C.extra
include C in
lemma rlt : r < 1 := by linarith only [C.end₂,C.ratio',mul_nonneg C.pos.le C.extra]
lemma time_pos (hw : 0 < w) : 0 < C.time w :=
  div_pos (mul_pos (sub_pos.mpr C.ratio') hw) C.pos
lemma final_w (w : ℝ) : w-κ.a*C.time w = C.ρ*w := by
  rw [time,mul_div_cancel₀ _ C.pos.ne']
  ring
lemma time_le (hw : 0 < w) : C.time w ≤ C.length w :=
  le_add_of_nonneg_right (mul_nonneg C.extra hw.le)
lemma final_r (w : ℝ) : w-κ.a*C.length w = r*w := by
  rw [length,mul_add,← sub_sub,C.final_w,C.end₂]
  ring
lemma time_stop (hw : 0 < w) : κ.a*C.time w < w :=
  sub_pos.mp ((C.final_w w).symm ▸ mul_pos C.ratio hw)
lemma length_stop (hw : 0 < w) : κ.a*C.length w < w :=
  sub_pos.mp ((C.final_r w).symm ▸ mul_pos C.rpos hw)
lemma wt (hw : 0 < w) (ht : t ≤ C.time w) : 0 < w-κ.a*t :=
  sub_pos.mpr ((mul_le_mul_of_nonneg_left ht C.pos.le).trans_lt (C.time_stop hw))

lemma Bcont (w : ℝ) : Continuous (C.B w) := by unfold B; fun_prop
lemma ang_cont (hw : 0 < w) (ht : t ≤ C.time w) : ContinuousAt (C.ang w) t := by
  have hB := (C.Bcont w).continuousAt (x:=t)
  have h := (C.wt hw ht).ne'
  unfold ang angle
  fun_prop (disch := assumption)

lemma Bsq (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) (C.time w)) :
    (C.B w t)^2 = (C.z*w)^2+κ.A*t*(2*w-κ.a*t) := by
  have h := C.wt hw ht.2
  have h' : 0 < 2*w-κ.a*t := by linarith
  have hA := κ.Apos
  have hp := ht.1
  exact sq_sqrt (by positivity)

lemma Bpos (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) : 0 < C.B w t := by
  have h := C.wt hw ht.2
  have h' : 0 < 2*w-κ.a*t := by linarith
  have hA := κ.Apos
  have hp := ht.1
  unfold B
  positivity

lemma Bder (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    HasDerivAt (C.B w) (κ.A*(w-κ.a*t)/C.B w t) t := by
  have hb := C.Bpos hw ht
  have h : 0 < (C.z*w)^2+κ.A*t*(2*w-κ.a*t) := sqrt_pos.mp hb
  have hh := (((((hasDerivAt_id' t).const_mul (κ.A)).mul
    (((hasDerivAt_id' t).const_mul κ.a).const_sub (2*w))).const_add ((C.z*w)^2)).sqrt h.ne')
  convert hh using 1 <;> try rfl
  unfold B
  dsimp only [Pi.mul_apply]
  ring

lemma ang_der (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    HasDerivAt (C.ang w) (κ.A/C.B w t) t := by
  have hb := C.Bpos hw ht
  have ha := C.pos
  have hA := κ.Apos
  have h := C.wt hw ht.2
  have hd := ((C.Bder hw ht).div (((hasDerivAt_id' t).const_mul κ.a).const_sub w) h.ne')
  convert (angle_der κ C.z _).comp t hd using 1 <;> try rfl
  unfold Param.b
  dsimp
  field_simp
  ring

lemma B_start (hw : 0 < w) : C.B w 0 = C.z*w := by
  simp [B,Real.sqrt_sq (mul_nonneg C.base hw.le)]
lemma ang_start (hw : 0 < w) : C.ang w 0 = arctan C.z := by
  rw [ang,C.B_start hw,mul_zero,sub_zero,mul_div_cancel_right₀ _ hw.ne',angle_start]

lemma B_end (hw : 0 < w) : C.B w (C.time w) = C.v*C.ρ*w := by
  have ha := C.pos
  have he := C.Bsq hw (right_mem_Icc.mpr (C.time_pos hw).le)
  have hv := C.base.trans_lt C.later
  have hr := C.ratio
  apply (sq_eq_sq₀ (C.Bpos hw ⟨C.time_pos hw,le_rfl⟩).le (by positivity)).mp
  rw [he]
  apply mul_left_cancel₀ ha.ne'
  have hk := C.final_w w
  linear_combination w^2 * C.circle -
    κ.A*(w-κ.a*C.time w+C.ρ*w) * hk

lemma ang_end (hw : 0 < w) : C.ang w (C.time w) = angle κ C.z C.v := by
  rw [ang,C.B_end hw,C.final_w,mul_assoc,mul_div_cancel_right₀ _ (mul_pos C.ratio hw).ne']

lemma ang_mono (hw : 0 < w) : StrictMonoOn (C.ang w) (Icc (0:ℝ) (C.time w)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ ht => (C.ang_cont hw ht.2).continuousWithinAt) ?_
  intro s hs
  rw [interior_Icc] at hs
  have h := Ioo_subset_Ioc_self hs
  rw [(C.ang_der hw h).deriv]
  exact div_pos (κ.Apos) (C.Bpos hw h)

lemma ang_mem (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) (C.time w)) :
    C.ang w t ∈ Icc (arctan C.z) (angle κ C.z C.v) := by
  have hh := (C.ang_mono hw).monotoneOn
  constructor
  · rw [← C.ang_start hw]
    exact hh (left_mem_Icc.mpr (C.time_pos hw).le) ht ht.1
  · rw [← C.ang_end hw]
    exact hh ht (right_mem_Icc.mpr (C.time_pos hw).le) ht.2

lemma ang_pos (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) : 0 < C.ang w t := by
  have h := C.ang_mono hw (left_mem_Icc.mpr (C.time_pos hw).le) (Ioc_subset_Icc_self ht) ht.1
  rw [C.ang_start hw] at h
  exact (arctan_nonneg.mpr C.base).trans_lt h

lemma sin_pos (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) : 0 < sin (C.ang w t) :=
  sin_pos_of_pos_of_lt_pi (C.ang_pos hw ht)
    ((C.ang_mem hw (Ioc_subset_Icc_self ht)).2.trans_lt
      (C.angle'.trans (by linarith [pi_pos])))

lemma angle_gt : arctan C.z < angle κ C.z C.v := by
  simpa using angle_mono κ C.z C.later
lemma angle_pos : 0 < angle κ C.z C.v := (arctan_nonneg.mpr C.base).trans_lt C.angle_gt

end Pattern
end PL01.Family
