import Family.Shape
/-! The convex limit m = 0 has a distinct formula for the position, but
all arcs have the same unit speed and moving frame equations. -/
open Set Filter Real
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Pattern
variable {d r w t : ℝ} (C : Pattern κ d r) (D : Axes E)
def g (w : ℝ) := (M C.z*w) • D.e
def T (w t : ℝ) := D.T (C.ang w t)
def N (w t : ℝ) := D.N (C.ang w t)
def Z (w t : ℝ) :=
  if κ.m=0 then
    ((-2*w*t+κ.a*t^2)/(2*M C.z*w)) • D.e +
      (M C.z*w/(2*κ.a)*(J (C.B w t/(w-κ.a*t))-J C.z)) • D.u
  else κ.m⁻¹ • (C.g D w+ (w-κ.a*t) • C.T D w t - C.B w t • C.N D w t)

lemma gnorm (hw : 0 < w) : ‖C.g D w‖ = M C.z*w := by
  simp [g,norm_smul,Real.norm_eq_abs,abs_of_pos (Mpos _),abs_of_pos hw,D.en]
lemma gu (w : ℝ) : ⟪C.g D w,D.u⟫ = 0 := by rw [g,real_inner_smul_left,D.eu,mul_zero]
lemma Tcont (hw : 0 < w) (ht : t ≤ C.time w) : ContinuousAt (C.T D w) t := by
  have h := C.ang_cont hw ht
  unfold T Axes.T
  fun_prop
lemma Ncont (hw : 0 < w) (ht : t ≤ C.time w) : ContinuousAt (C.N D w) t := by
  have h := C.ang_cont hw ht
  unfold N Axes.N
  fun_prop
lemma Zcont (hw : 0 < w) (ht : t ≤ C.time w) : ContinuousAt (C.Z D w) t := by
  have h := C.Tcont D hw ht
  have h' := C.Ncont D hw ht
  have hb := C.Bcont w
  have hv := (C.wt hw ht).ne'
  unfold Z
  by_cases hm : κ.m=0
  · simp only [ite_eq_left hm,J]
    fun_prop (disch:=first |assumption | positivity)
  · simp only [ite_eq_right hm]
    fun_prop
lemma Tder (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    HasDerivAt (C.T D w) ((κ.A/C.B w t) • C.N D w t) t :=
  D.Td (C.ang_der hw ht)
lemma Nder (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    HasDerivAt (C.N D w) ((-(κ.A/C.B w t)) • C.T D w t) t :=
  D.Nd (C.ang_der hw ht)


lemma cvx_size (hm : κ.m=0) (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) (C.time w)) :
    (w-κ.a*t)^2+(C.B w t)^2 = (M C.z*w)^2 := by
  rw [C.Bsq hw ht,mul_pow (M C.z),Msq,Param.A,hm]
  ring

lemma cvx_dir (hm : κ.m=0) (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) (C.time w)) :
    cos (C.ang w t) = (w-κ.a*t)/(M C.z*w) ∧
      sin (C.ang w t) = C.B w t/(M C.z*w) := by
  have hv := C.wt hw ht.2
  have hM := Mpos C.z
  have he : √(1+(C.B w t/(w-κ.a*t))^2)=M C.z*w/(w-κ.a*t) := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity),div_pow,div_pow]
    field_simp
    linarith only [C.cvx_size hm hw ht]
  rw [ang,angle_convex hm,cos_arctan,sin_arctan,he]
  constructor <;> field_simp

lemma cvx_aux (hm : κ.m=0) (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    HasDerivAt (fun s => J (C.B w s/(w-κ.a*s)))
      (2*κ.a*C.B w t/(M C.z*w)^2) t := by
  have hv := C.wt hw ht.2
  have hb := C.Bpos hw ht
  have hM := Mpos C.z
  have hu := J_der (C.B w t/(w-κ.a*t))
  have hd := hu.comp t ((C.Bder hw ht).div
    (((hasDerivAt_id' t).const_mul κ.a).const_sub w) hv.ne')
  have eq : 1+(C.B w t/(w-κ.a*t))^2 = (M C.z*w)^2/(w-κ.a*t)^2 := by
    rw [div_pow]
    field_simp
    linarith only [C.cvx_size hm hw (Ioc_subset_Icc_self ht)]
  rw [eq,Param.A,hm,add_zero] at hd
  convert hd using 1 <;> try rfl
  field_simp
  linarith only [congrArg (κ.a * ·) (C.cvx_size hm hw (Ioc_subset_Icc_self ht))]
lemma Zder (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    HasDerivAt (C.Z D w) (C.T D w t) t := by
  by_cases hm : κ.m=0
  · have hM := Mpos C.z
    have ha := κ.ha
    have hc := C.cvx_dir hm hw (Ioc_subset_Icc_self ht)
    have hd := (hasDerivAt_id' t)
    have h₁ := (((hd.const_mul (-2*w)).add ((hd.pow 2).const_mul κ.a)).div_const
      (2*M C.z*w)).smul_const D.e
    have h₂ := (((C.cvx_aux hm hw ht).sub_const (J C.z)).const_mul
      (M C.z*w/(2*κ.a))).smul_const D.u
    unfold Z
    simp only [ite_eq_left hm,T,Axes.T,hc.1,hc.2]
    convert h₁.add h₂ using 1 <;> try rfl
    match_scalars <;> field_simp
    ring
  unfold Z
  simp only [ite_eq_right hm]
  have h₁ := (((hasDerivAt_id' t).const_mul κ.a).const_sub w).smul (C.Tder D hw ht)
  have h₂ := (C.Bder hw ht).smul (C.Nder D hw ht)
  convert ((h₁.const_add (C.g D w)).sub h₂).const_smul κ.m⁻¹ using 1 <;> try rfl
  have hb := C.Bpos hw ht
  unfold Param.A
  match_scalars <;> field_simp <;> ring

lemma start_frame (w : ℝ) :
    C.g D w = (-w) • D.T (arctan C.z)+(C.z*w) • D.N (arctan C.z) := by
  have hm := Mpos C.z
  rw [g,D.frame (arctan C.z),Real.cos_arctan,Real.sin_arctan]
  change (M C.z*w) • ((-(1/M C.z)) • _+(C.z/M C.z) • _) = _
  match_scalars <;> field_simp


lemma Z_start (hw : 0 < w) : C.Z D w 0 = 0 := by
  by_cases hm : κ.m=0
  · simp [Z,hm,C.B_start hw,mul_div_cancel_right₀ _ hw.ne']
  rw [Z,ite_eq_right hm,C.start_frame D,T,N,C.ang_start hw,C.B_start hw]
  module

lemma normal (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) (C.time w)) :
    C.g D w-κ.m • C.Z D w t =
    (-(w-κ.a*t)) • C.T D w t+C.B w t • C.N D w t := by
  by_cases hm : κ.m=0
  · have hc := C.cvx_dir hm hw ht
    rw [hm,zero_smul,sub_zero,g,D.frame (C.ang w t),T,N,hc.1]
    have hM := Mpos C.z
    rw [hc.2]
    match_scalars <;> field_simp
  rw [Z,ite_eq_right hm,smul_smul,mul_inv_cancel₀ hm]
  module

lemma edge (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) (C.time w)) :
    2*⟪C.g D w,C.Z D w t⟫ - κ.m*‖C.Z D w t‖^2 = -2*w*t+κ.a*t^2 := by
  by_cases hm : κ.m=0
  · have hM := Mpos C.z
    rw [Z,ite_eq_left hm,g,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,D.en,D.eu,hm]
    field_simp
    ring
  have he := congrArg (fun v => ‖v‖^2) (C.normal D hw ht)
  rw [norm_sub_sq_real,C.gnorm D hw,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      mul_pow |κ.m|,sq_abs,T,N,axes_sq (D.Tnorm _) (D.Nnorm _) (D.TN _),
      C.Bsq hw ht] at he
  rw [mul_pow,Msq] at he
  unfold Param.A at he
  apply mul_left_cancel₀ hm
  linarith only [he]

lemma Z_end (hw : 0 < w) : C.Z D w (C.time w) + d • C.g D w =
    (C.P*w) • C.T D w (C.time w)+(C.z*r*w) • C.N D w (C.time w) := by
  by_cases hm : κ.m=0
  · have hr := C.ratio
    have ha := C.pos
    have hM := Mpos C.z
    have e1 : (-2*w*C.time w+κ.a*(C.time w)^2)/(2*M C.z*w) =
        (-(1-C.ρ^2)/(2*κ.a*M C.z))*w := by
      unfold time
      field_simp
      ring
    rw [Z,ite_eq_left hm,e1,C.B_end hw,C.final_w,mul_assoc C.v,mul_div_cancel_right₀ _
        (mul_pos hr hw).ne',g,T,N,C.ang_end hw,angle_convex hm,Axes.T,Axes.N]
    rw [show M C.z*w/(2*κ.a)*(J C.v-J C.z)=M C.z*(J C.v-J C.z)/(2*κ.a)*w by ring]
    match_scalars <;> linarith only [congrArg (· * w) (C.convex₁ hm),congrArg (· * w) (C.convex₂ hm)]
  apply smul_right_injective E hm
  dsimp only
  rw [Z,ite_eq_right hm,smul_add,smul_smul,mul_inv_cancel₀ hm,one_smul,C.final_w,
    C.B_end hw,T,N,C.ang_end hw,g,D.frame (angle κ C.z C.v)]
  match_scalars <;> linarith only [congrArg (· * w) C.coord₁,congrArg (· * w) C.coord₂]

lemma weighted_Tder (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    HasDerivAt (fun s => (C.B w s)⁻¹ • C.T D w s)
      ((κ.A/(C.B w t)^3) • (C.g D w-κ.m • C.Z D w t)) t := by
  have hb := C.Bpos hw ht
  rw [C.normal D hw (Ioc_subset_Icc_self ht)]
  convert ((C.Bder hw ht).inv hb.ne').smul (C.Tder D hw ht) using 1 <;> try rfl
  simp only [Pi.inv_apply]
  match_scalars <;> field_simp

/-- The tangent remains continuous at the possibly singular initial point. -/
lemma Zder_start (hw : 0 < w) :
    HasDerivWithinAt (C.Z D w) (C.T D w 0) (Ici 0) 0 := by
  have hs := Ioo_mem_nhdsGT (C.time_pos hw)
  apply hasDerivWithinAt_Ici_of_tendsto_deriv
    (s:=Ioo 0 (C.time w)) (fun s hs => (C.Zder D hw (Ioo_subset_Ioc_self hs)).differentiableAt.differentiableWithinAt)
    (C.Zcont D hw (C.time_pos hw).le).continuousWithinAt hs
  refine ((C.Tcont D hw (C.time_pos hw).le).continuousWithinAt
    (s:=Ioi 0)).congr' ?_
  filter_upwards [hs] with x hx
  exact (C.Zder D hw (Ioo_subset_Ioc_self hx)).deriv.symm

lemma ZderOn (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) (C.time w)) :
    HasDerivWithinAt (C.Z D w) (C.T D w t) (Icc 0 (C.time w)) t := by
  rcases ht.1.eq_or_lt with h|h
  · subst t
    exact (C.Zder_start D hw).mono Icc_subset_Ici_self
  · exact (C.Zder D hw ⟨h,ht.2⟩).hasDerivWithinAt

lemma Zbound (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) (C.time w)) : ‖C.Z D w t‖ ≤ t := by
  have h := (convex_Icc (0:ℝ) (C.time w)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ h => C.ZderOn D hw h) (fun _ _ => (D.Tnorm _).le)
    (left_mem_Icc.mpr (C.time_pos hw).le) ht
  simpa [C.Z_start D hw,Real.norm_eq_abs,abs_of_nonneg ht.1] using h
end Pattern
end PL01.Family
