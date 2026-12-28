import PL01.Outer
/-! Scalar description of a turning arc and its stopping rule.
All endpoint lengths in Pattern correspond to unit initial tangential magnitude.
The parameter w used in the curves allows arbitrary positive rescalings. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01

def b (a : ℝ) := A a / a
def K (a : ℝ) := √(b a)
def M (z : ℝ) := √(1+z^2)
def angle (a z v : ℝ) := arctan z + K a*(arctan (v/K a)-arctan (z/K a))

variable {a z v : ℝ}
lemma b_gt (ha : 0 < a) : 1 < b a := by
  unfold b A
  rw [lt_div_iff₀ ha]
  linarith

lemma bpos (ha : 0 < a) : 0 < b a := zero_lt_one.trans (b_gt ha)
lemma Kpos (ha : 0 < a) : 0 < K a := sqrt_pos.mpr (bpos ha)
lemma Ksq (ha : 0 < a) : K a ^ 2 = b a := sq_sqrt (bpos ha).le
lemma Krel (ha : 0 < a) : a*(K a)^2 = A a := by rw [Ksq ha,b,mul_div_cancel₀ _ ha.ne']
lemma Kgt (ha : 0 < a) : 1 < K a := by nlinarith [Ksq ha,b_gt ha,Kpos ha]
lemma Mpos (z : ℝ) : 0 < M z := by unfold M; positivity
lemma Msq (z : ℝ) : (M z)^2 = 1+z^2 := sq_sqrt (by positivity)
@[simp] lemma Mzero : M 0 = 1 := by simp [M]

lemma angle_mono (ha : 0 < a) (z : ℝ) : StrictMono (angle a z) := by
  intro x y hxy
  have h := Kpos ha
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right
    (arctan_strictMono (div_lt_div_of_pos_right hxy h)) _) h) _

@[simp] lemma angle_start (a z : ℝ) : angle a z z = arctan z := by simp [angle]

lemma angle_der (ha : 0 < a) (z v : ℝ) :
    HasDerivAt (angle a z) (b a/(b a+v^2)) v := by
  have hk := Kpos ha
  have hb := bpos ha
  have h := (((((hasDerivAt_id' v).div_const (K a)).arctan).sub_const
    (arctan (z/K a))).const_mul (K a)).const_add (arctan z)
  convert h using 1 <;> try rfl
  rw [← Ksq ha]
  field_simp

/-- A scalar certificate. The actual length of the curved part is
w(1-ρ)/a, and the optional straight length is w Δ. -/
structure Pattern (a d r : ℝ) where
  pos : 0 < a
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
  circle : A a + a*z^2 = (A a+a*v^2)*ρ^2
  angle' : angle a z v < π/2
  tangent : 0 < P
  extra : 0 ≤ Δ
  end₁ : r = P + Δ
  end₂ : ρ = r + a*Δ
  flat : z*Δ = 0
  coord₁ : (2+d)*M z*cos (angle a z v) = 2*ρ-P
  coord₂ : (2+d)*M z*sin (angle a z v) = 2*v*ρ+z*r

namespace Pattern
variable {a d r w t : ℝ} (C : Pattern a d r)

def time (w : ℝ) := (1-C.ρ)*w/a
def length (w : ℝ) := C.time w + C.Δ*w
def B (w t : ℝ) := √((C.z*w)^2+A a*t*(2*w-a*t))
def ang (w t : ℝ) := angle a C.z (C.B w t / (w-a*t))

include C in
lemma rpos : 0 < r := C.end₁.symm ▸ add_pos_of_pos_of_nonneg C.tangent C.extra
include C in
lemma rlt : r < 1 := by linarith only [C.end₂,C.ratio',mul_nonneg C.pos.le C.extra]
lemma time_pos (hw : 0 < w) : 0 < C.time w :=
  div_pos (mul_pos (sub_pos.mpr C.ratio') hw) C.pos
lemma final_w (w : ℝ) : w-a*C.time w = C.ρ*w := by
  rw [time,mul_div_cancel₀ _ C.pos.ne']
  ring
lemma time_le (hw : 0 < w) : C.time w ≤ C.length w :=
  le_add_of_nonneg_right (mul_nonneg C.extra hw.le)
lemma final_r (w : ℝ) : w-a*C.length w = r*w := by
  rw [length,mul_add,← sub_sub,C.final_w,C.end₂]
  ring
lemma time_stop (hw : 0 < w) : a*C.time w < w :=
  sub_pos.mp ((C.final_w w).symm ▸ mul_pos C.ratio hw)
lemma length_stop (hw : 0 < w) : a*C.length w < w :=
  sub_pos.mp ((C.final_r w).symm ▸ mul_pos C.rpos hw)
lemma wt (hw : 0 < w) (ht : t ≤ C.time w) : 0 < w-a*t :=
  sub_pos.mpr ((mul_le_mul_of_nonneg_left ht C.pos.le).trans_lt (C.time_stop hw))

lemma Bcont (w : ℝ) : Continuous (C.B w) := by unfold B; fun_prop
lemma ang_cont (hw : 0 < w) (ht : t ≤ C.time w) : ContinuousAt (C.ang w) t := by
  have hB := (C.Bcont w).continuousAt (x:=t)
  have h := (C.wt hw ht).ne'
  unfold ang angle
  fun_prop (disch := assumption)

lemma Bsq (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) (C.time w)) :
    (C.B w t)^2 = (C.z*w)^2+A a*t*(2*w-a*t) := by
  have h := C.wt hw ht.2
  have h' : 0 < 2*w-a*t := by linarith
  have hA := apos C.pos
  have hp := ht.1
  exact sq_sqrt (by positivity)

lemma Bpos (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) : 0 < C.B w t := by
  have h := C.wt hw ht.2
  have h' : 0 < 2*w-a*t := by linarith
  have hA := apos C.pos
  have hp := ht.1
  unfold B
  positivity

lemma Bder (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    HasDerivAt (C.B w) (A a*(w-a*t)/C.B w t) t := by
  have hb := C.Bpos hw ht
  have h : 0 < (C.z*w)^2+A a*t*(2*w-a*t) := sqrt_pos.mp hb
  have hh := (((((hasDerivAt_id' t).const_mul (A a)).mul
    (((hasDerivAt_id' t).const_mul a).const_sub (2*w))).const_add ((C.z*w)^2)).sqrt h.ne')
  convert hh using 1 <;> try rfl
  unfold B
  dsimp only [Pi.mul_apply]
  ring

lemma ang_der (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    HasDerivAt (C.ang w) (A a/C.B w t) t := by
  have hb := C.Bpos hw ht
  have ha := C.pos
  have hA := apos ha
  have h := C.wt hw ht.2
  have hd := ((C.Bder hw ht).div (((hasDerivAt_id' t).const_mul a).const_sub w) h.ne')
  convert (angle_der ha C.z _).comp t hd using 1 <;> try rfl
  unfold b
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
    A a*(w-a*C.time w+C.ρ*w) * hk

lemma ang_end (hw : 0 < w) : C.ang w (C.time w) = angle a C.z C.v := by
  rw [ang,C.B_end hw,C.final_w,mul_assoc,mul_div_cancel_right₀ _ (mul_pos C.ratio hw).ne']

lemma ang_mono (hw : 0 < w) : StrictMonoOn (C.ang w) (Icc (0:ℝ) (C.time w)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ ht => (C.ang_cont hw ht.2).continuousWithinAt) ?_
  intro s hs
  rw [interior_Icc] at hs
  have h := Ioo_subset_Ioc_self hs
  rw [(C.ang_der hw h).deriv]
  exact div_pos (apos C.pos) (C.Bpos hw h)

lemma ang_mem (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) (C.time w)) :
    C.ang w t ∈ Icc (arctan C.z) (angle a C.z C.v) := by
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

lemma angle_gt : arctan C.z < angle a C.z C.v := by
  simpa using angle_mono C.pos C.z C.later
lemma angle_pos : 0 < angle a C.z C.v := (arctan_nonneg.mpr C.base).trans_lt C.angle_gt

end Pattern
end PL01
