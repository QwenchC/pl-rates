import PL01.Segments
/-! Bound on the angle of a turn and invariance of the sector under reflection. -/
open Set Filter Real
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01

lemma atan_difference (x y : ℝ) :
    cos (arctan y-arctan x) - x*sin (arctan y-arctan x) = M x/M y := by
  rw [cos_sub,sin_sub,cos_arctan,sin_arctan,cos_arctan,sin_arctan]
  change 1/M y*(1/M x)+y/M y*(x/M x)-x*(y/M y*(1/M x)-1/M y*(x/M x))=_
  have hx := Mpos x
  have hy := Mpos y
  field_simp
  linarith only [Msq x]

namespace Pattern
variable {a d r : ℝ} (C : Pattern a d r)
def turn := angle a C.z C.v-arctan C.z
def sumAng := angle a C.z C.v+arctan C.z

lemma turn_pos : 0 < C.turn := sub_pos.mpr C.angle_gt
lemma turn_lt : C.turn < π/2 := (sub_le_self _ (arctan_nonneg.mpr C.base)).trans_lt C.angle'

lemma ratio_rot : cos (C.turn/K a) - C.z/K a*sin (C.turn/K a) = C.ρ := by
  have ha := C.pos
  have hk := Kpos ha
  have h1 := Mpos (C.z/K a)
  have h2 := Mpos (C.v/K a)
  have hr := C.ratio
  have he : C.turn/K a = arctan (C.v/K a)-arctan (C.z/K a) := by
    rw [turn,angle,add_sub_cancel_left,mul_div_cancel_left₀ _ hk.ne']
  rw [he,atan_difference,div_eq_iff h2.ne']
  apply (sq_eq_sq₀ h1.le (by positivity)).mp
  rw [mul_pow,Msq,Msq]
  field_simp
  apply mul_left_cancel₀ ha.ne'
  linear_combination C.circle+(1-C.ρ^2)*Krel ha

lemma cosine_aux : 3*cone a ≤ cos (C.turn/K a) := by
  have ha := C.pos
  have hk := Kpos ha
  have hA := apos ha
  have hh : C.turn^2 ≤ 5/2 := by
    nlinarith only [C.turn_pos,C.turn_lt,pi_lt_d2]
  refine le_trans ?_ one_sub_sq_div_two_le_cos
  apply le_of_mul_le_mul_left _ hA
  have he : A a*(C.turn/K a)^2 = a*C.turn^2 := by
    rw [← Krel ha]
    field_simp
  unfold cone A at *
  linarith only [he,mul_le_mul_of_nonneg_left hh ha.le,sq_nonneg (2*a-1/2),sq_nonneg a]

lemma cosine : cone a ≤ cos C.turn := by
  have hz := C.base
  have ha := C.pos
  have hk := Kgt ha
  have hk' := Kpos ha
  have hm := Mpos C.z
  have ht := C.turn_pos
  have hp := C.turn_lt
  have hq : 0 < C.turn/K a := div_pos ht hk'
  have hq' : C.turn/K a ≤ C.turn := div_le_self ht.le hk.le
  have h₁ : C.z/K a*sin (C.turn/K a) ≤ C.z*sin C.turn := by
    exact mul_le_mul (div_le_self hz hk.le)
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hp.le hq')
      (sin_nonneg_of_nonneg_of_le_pi hq.le (by linarith [pi_pos])) hz
  have h₂ : cos C.turn-C.z*sin C.turn = M C.z*cos (angle a C.z C.v) := by
    unfold turn
    rw [cos_sub,sin_sub,cos_arctan,sin_arctan]
    change cos _*(1/M C.z)+sin _*(C.z/M C.z)-
      C.z*(sin _*(1/M C.z)-cos _*(C.z/M C.z)) = _
    field_simp
    linear_combination -cos (angle a C.z C.v)*Msq C.z
  have h₃ : C.ρ ≤ 3*(M C.z*cos (angle a C.z C.v)) := by
    have hcos : 0 < cos (angle a C.z C.v) :=
      cos_pos_of_mem_Ioo ⟨by linarith [C.angle_pos,pi_pos],C.angle'⟩
    linarith only [C.coord₁,C.end₁,C.end₂,C.extra,mul_nonneg ha.le C.extra,
      mul_le_mul_of_nonneg_right C.step' (mul_pos hm hcos).le]
  linarith only [C.cosine_aux,C.ratio_rot,h₁,h₂,h₃,mul_nonneg hz
    (sin_nonneg_of_nonneg_of_le_pi ht.le (by linarith [pi_pos]))]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : Axes E)
def sector := D.T '' Icc (arctan C.z) (angle a C.z C.v)
def nextAxes := D.flip C.sumAng

lemma in_sector {w t : ℝ} (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) (C.time w)) :
    C.T D w t ∈ C.sector D := mem_image_of_mem _ (C.ang_mem hw ht)

lemma in_sector_end : D.T (angle a C.z C.v) ∈ C.sector D :=
  mem_image_of_mem _ (right_mem_Icc.mpr C.angle_gt.le)
lemma sector_cos {u v : E} (hu : u ∈ C.sector D) (hv : v ∈ C.sector D) :
    cos C.turn ≤ ⟪u,v⟫ := by
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  rw [D.TT,← cos_abs (x-y)]
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [C.turn_lt,pi_pos])
  rw [abs_sub_le_iff,turn]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
lemma sector_chord {u v : E} (hu : u ∈ C.sector D) (hv : v ∈ C.sector D) :
    cone a ≤ ⟪u,v⟫ := C.cosine.trans (C.sector_cos D hu hv)
lemma sector_forward {u : E} (hu : u ∈ C.sector D) : Forward (C.sector D) u :=
  fun _ hv => (cos_pos_of_mem_Ioo
    ⟨by linarith [C.turn_pos,pi_pos],C.turn_lt⟩).le.trans (C.sector_cos D hu hv)
lemma sector_normal {u : E} (hu : u ∈ C.sector D) : ⟪D.N (angle a C.z C.v),u⟫ ≤ 0 := by
  obtain ⟨x,hx,rfl⟩ := hu
  rw [D.NT]
  exact sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hx.2)
    (by linarith [C.angle',pi_pos,hx.1,arctan_nonneg.mpr C.base])

lemma next_sector : C.sector (C.nextAxes D) = C.sector D := by
  ext u
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨C.sumAng-x,?_,(D.flip_T C.sumAng x).symm⟩
    unfold sumAng
    constructor <;> linarith [hx.1,hx.2]
  · rintro ⟨x,hx,rfl⟩
    refine ⟨C.sumAng-x,?_,?_⟩
    · unfold sumAng
      constructor <;> linarith [hx.1,hx.2]
    rw [nextAxes,D.flip_T,sub_sub_cancel]
lemma next_g (w : ℝ) : C.g (C.nextAxes D) w =
    (-w) • D.T (angle a C.z C.v)-(C.z*w) • D.N (angle a C.z C.v) := by
  rw [C.start_frame,nextAxes,D.flip_T,D.flip_N,sumAng,add_sub_cancel_right]
  module
end Pattern
end PL01
