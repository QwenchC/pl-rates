import PL01.Shape
/-! Orthonormal frames, arcs on the active constraint and endpoint formulae. -/
open Set Filter Real
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[ext] structure Axes (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  e : E
  u : E
  en : ‖e‖ = 1
  un : ‖u‖ = 1
  eu : ⟪e,u⟫ = 0

lemma axes_inner {e u : E} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (heu : ⟪e,u⟫ = 0)
    (x y z w : ℝ) : ⟪x • e+y • u,z • e+w • u⟫ = x*z+y*w := by
  have hue : ⟪u,e⟫ = 0 := by rw [real_inner_comm,heu]
  simp [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    he,hu,heu,hue]
  ring

lemma axes_sq {e u : E} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (heu : ⟪e,u⟫ = 0)
    (x y : ℝ) : ‖x • e+y • u‖^2 = x^2+y^2 := by
  rw [←real_inner_self_eq_norm_sq,axes_inner he hu heu]
  ring

namespace Axes
variable (D : Axes E)
def T (x : ℝ) := (-cos x) • D.e + sin x • D.u
def N (x : ℝ) := sin x • D.e + cos x • D.u

lemma Tnorm (x : ℝ) : ‖D.T x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [T,axes_sq D.en D.un D.eu,neg_sq,cos_sq_add_sin_sq,one_pow]
lemma Nnorm (x : ℝ) : ‖D.N x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [N,axes_sq D.en D.un D.eu,sin_sq_add_cos_sq,one_pow]
lemma TT (x y : ℝ) : ⟪D.T x,D.T y⟫ = cos (x-y) := by
  rw [T,T,axes_inner D.en D.un D.eu,cos_sub]
  ring
lemma NT (x y : ℝ) : ⟪D.N x,D.T y⟫ = sin (y-x) := by
  rw [N,T,axes_inner D.en D.un D.eu,sin_sub]
  ring
lemma TN (x : ℝ) : ⟪D.T x,D.N x⟫ = 0 := by rw [real_inner_comm,D.NT,sub_self,sin_zero]
lemma Tu (x : ℝ) : ⟪D.T x,D.u⟫ = sin x := by
  simp [T,inner_add_left,real_inner_smul_left,D.eu,D.un]
lemma Nu (x : ℝ) : ⟪D.N x,D.u⟫ = cos x := by
  simp [N,inner_add_left,real_inner_smul_left,D.eu,D.un]
lemma frame (x : ℝ) : D.e = (-cos x) • D.T x + sin x • D.N x := by
  unfold T N
  calc
    _ = (sin x^2+cos x^2) • D.e := by rw [sin_sq_add_cos_sq,one_smul]
    _ = _ := by module
lemma Td {f : ℝ → ℝ} {g t : ℝ} (h : HasDerivAt f g t) :
    HasDerivAt (fun s => D.T (f s)) (g • D.N (f t)) t := by
  convert (h.cos.neg.smul_const D.e).add (h.sin.smul_const D.u) using 1 <;> try rfl
  unfold N
  module
lemma Nd {f : ℝ → ℝ} {g t : ℝ} (h : HasDerivAt f g t) :
    HasDerivAt (fun s => D.N (f s)) ((-g) • D.T (f t)) t := by
  convert (h.sin.smul_const D.e).add (h.cos.smul_const D.u) using 1 <;> try rfl
  unfold T
  module

def flip (θ : ℝ) : Axes E where
  e := -(D.T θ)
  u := -(D.N θ)
  en := by rw [norm_neg,D.Tnorm]
  un := by rw [norm_neg,D.Nnorm]
  eu := by rw [inner_neg_left,inner_neg_right,D.TN,neg_zero,neg_zero]

lemma flip_T (θ x : ℝ) : (D.flip θ).T x = D.T (θ-x) := by
  simp only [flip,T,N,cos_sub,sin_sub]
  module
lemma flip_N (θ x : ℝ) : (D.flip θ).N x = -D.N (θ-x) := by
  simp only [flip,T,N,cos_sub,sin_sub]
  module
lemma flip_flip (θ : ℝ) : (D.flip θ).flip θ = D := by
  apply Axes.ext
  · change -((D.flip θ).T θ) = D.e
    rw [D.flip_T,sub_self]
    simp [T]
  · change -((D.flip θ).N θ) = D.u
    rw [D.flip_N,sub_self]
    simp [N]
end Axes

namespace Pattern
variable {a d r w t : ℝ} (C : Pattern a d r) (D : Axes E)
def g (w : ℝ) := (M C.z*w) • D.e
def T (w t : ℝ) := D.T (C.ang w t)
def N (w t : ℝ) := D.N (C.ang w t)
def Z (w t : ℝ) := (2:ℝ) • (C.g D w+ (w-a*t) • C.T D w t - C.B w t • C.N D w t)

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
  unfold Z
  fun_prop
lemma Tder (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    HasDerivAt (C.T D w) ((A a/C.B w t) • C.N D w t) t :=
  D.Td (C.ang_der hw ht)
lemma Nder (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    HasDerivAt (C.N D w) ((-(A a/C.B w t)) • C.T D w t) t :=
  D.Nd (C.ang_der hw ht)

lemma Zder (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    HasDerivAt (C.Z D w) (C.T D w t) t := by
  have h₁ := (((hasDerivAt_id' t).const_mul a).const_sub w).smul (C.Tder D hw ht)
  have h₂ := (C.Bder hw ht).smul (C.Nder D hw ht)
  convert ((h₁.const_add (C.g D w)).sub h₂).const_smul (2:ℝ) using 1 <;> try rfl
  have hb := C.Bpos hw ht
  unfold A
  match_scalars <;> field_simp <;> ring

lemma start_frame (w : ℝ) :
    C.g D w = (-w) • D.T (arctan C.z)+(C.z*w) • D.N (arctan C.z) := by
  have hm := Mpos C.z
  rw [g,D.frame (arctan C.z),Real.cos_arctan,Real.sin_arctan]
  change (M C.z*w) • ((-(1/M C.z)) • _+(C.z/M C.z) • _) = _
  match_scalars <;> field_simp

lemma Z_start (hw : 0 < w) : C.Z D w 0 = 0 := by
  rw [Z,C.start_frame D,T,N,C.ang_start hw,C.B_start hw]
  module
lemma normal (w t : ℝ) : C.g D w-(1/2:ℝ) • C.Z D w t =
    (-(w-a*t)) • C.T D w t+C.B w t • C.N D w t := by
  unfold Z
  module

lemma edge (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) (C.time w)) :
    2*⟪C.g D w,C.Z D w t⟫ - 1/2*‖C.Z D w t‖^2 = -2*w*t+a*t^2 := by
  have he := congrArg (fun v => ‖v‖^2) (C.normal D w t)
  rw [norm_sub_sq_real,C.gnorm D hw,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 1/2),T,N,axes_sq (D.Tnorm _) (D.Nnorm _) (D.TN _),
      C.Bsq hw ht] at he
  rw [mul_pow,Msq] at he
  unfold A at he
  linarith only [he]

lemma Z_end (hw : 0 < w) : C.Z D w (C.time w) + d • C.g D w =
    (C.P*w) • C.T D w (C.time w)+(C.z*r*w) • C.N D w (C.time w) := by
  rw [Z,C.final_w,C.B_end hw,T,N,C.ang_end hw,g,D.frame (angle a C.z C.v)]
  match_scalars <;> linarith only [congrArg (· * w) C.coord₁,congrArg (· * w) C.coord₂]

lemma weighted_Tder (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    HasDerivAt (fun s => (C.B w s)⁻¹ • C.T D w s)
      ((A a/(C.B w t)^3) • (C.g D w-(1/2:ℝ) • C.Z D w t)) t := by
  have hb := C.Bpos hw ht
  rw [C.normal D]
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
end PL01
