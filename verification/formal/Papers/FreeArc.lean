import Family.Upper
/-! Reuse the free-arc calculus before assuming either endpoint coordinate identity. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
structure FreeArc (κ : Param) (d r : ℝ) where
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
namespace FreeArc
variable {d r w t : ℝ} (C : FreeArc κ d r)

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

end FreeArc
end PL01.Family
