import Family.Arc
/-! A positive transverse Jacobi field with explicit control at the initial point. -/
open Set Filter Real
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Pattern
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {κ : Param} {d r w t : ℝ} (C : Pattern κ d r) (D : Axes E)

def X (w t : ℝ) := ⟪C.Z D w t,D.u⟫
def Y (w t : ℝ) := sin (C.ang w t)
def q (w t : ℝ) := C.Y w t / C.X D w t

lemma X_cont (hw : 0 < w) : ContinuousOn (C.X D w) (Icc 0 (C.time w)) :=
  fun _ hs => ((C.Zcont D hw hs.2).inner continuousAt_const).continuousWithinAt

lemma Y_cont (hw : 0 < w) : ContinuousOn (C.Y w) (Icc 0 (C.time w)) :=
  fun _ hs => (Real.continuous_sin.continuousAt.comp (C.ang_cont hw hs.2)).continuousWithinAt

lemma X_start (hw : 0 < w) : C.X D w 0 = 0 := by rw [X,C.Z_start D hw,inner_zero_left]

lemma Xder (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    HasDerivAt (C.X D w) (C.Y w t) t := by
  have h := (C.Zder D hw ht).inner ℝ (hasDerivAt_const t D.u)
  rw [inner_zero_right,zero_add,T,D.Tu] at h
  exact h

lemma Yder (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    HasDerivAt (C.Y w) (cos (C.ang w t)*(κ.A/C.B w t)) t :=
  (C.ang_der hw ht).sin

lemma X_pos (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) : 0 < C.X D w t := by
  have h : StrictMonoOn (C.X D w) (Icc (0:ℝ) (C.time w)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (C.X_cont D hw)
    intro s hs
    rw [interior_Icc] at hs
    rw [(C.Xder D hw (Ioo_subset_Ioc_self hs)).deriv]
    exact C.sin_pos hw (Ioo_subset_Ioc_self hs)
  rw [← C.X_start D hw]
  exact h (left_mem_Icc.mpr (C.time_pos hw).le) (Ioc_subset_Icc_self ht) ht.1

lemma X_eq (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    κ.m*C.X D w t = (w-κ.a*t)*C.Y w t-C.B w t*cos (C.ang w t) := by
  have he := congrArg (fun x => ⟪x,D.u⟫) (C.normal D hw (Ioc_subset_Icc_self ht))
  simp only [inner_sub_left,inner_add_left,C.gu,real_inner_smul_left,T,N,D.Tu,D.Nu] at he
  unfold X Y
  linarith only [he]

lemma slow (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    t*(cos (C.ang w t)*(κ.A/C.B w t)) ≤ C.Y w t := by
  have hB : StrictMonoOn (C.B w) (Icc 0 (C.time w)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (C.Bcont _).continuousOn ?_
    intro s hs
    rw [interior_Icc] at hs
    have hu := Ioo_subset_Ioc_self hs
    rw [(C.Bder hw hu).deriv]
    exact div_pos (mul_pos κ.Apos (C.wt hw hu.2)) (C.Bpos hw hu)
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (C.Y w)
    (fun s => cos (C.ang w s)*(κ.A/C.B w s)) ht.1
    ((C.Y_cont hw).mono (Icc_subset_Icc_right ht.2))
    (fun _ hs => C.Yder hw ⟨hs.1,hs.2.le.trans ht.2⟩)
  have hs' : s ∈ Ioc 0 (C.time w) := ⟨hs.1,hs.2.le.trans ht.2⟩
  have ha := (C.ang_mono hw) (Ioc_subset_Icc_self hs') (Ioc_subset_Icc_self ht) hs.2
  have hb := hB (Ioc_subset_Icc_self hs') (Ioc_subset_Icc_self ht) hs.2
  have hu := ((C.ang_mem hw (Ioc_subset_Icc_self ht)).2.trans_lt C.angle')
  have hc : 0 ≤ cos (C.ang w t) :=
    (cos_pos_of_mem_Ioo ⟨by linarith [C.ang_pos hw ht,pi_pos],hu⟩).le
  have hc' := cos_le_cos_of_nonneg_of_le_pi (C.ang_pos hw hs').le
    (show C.ang w t ≤ π by linarith [pi_pos]) ha.le
  have h₀ : 0 ≤ C.Y w 0 := by
    rw [Y,C.ang_start hw,Real.sin_arctan]
    exact div_nonneg C.base (sqrt_nonneg _)
  rw [sub_zero,eq_div_iff ht.1.ne'] at he
  have hk := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left κ.Apos.le (C.Bpos hw hs') hb.le) hc) ht.1.le
  have hk' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc'
    (div_pos κ.Apos (C.Bpos hw hs')).le) ht.1.le
  linarith only [he,h₀,hk,hk']

lemma q_bound (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) : C.q D w t*t ≤ 2 := by
  have h : MonotoneOn (fun s => 2*C.X D w s-s*C.Y w s) (Icc (0:ℝ) (C.time w)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f':=fun s =>
      2*C.Y w s-(1*C.Y w s+s*(cos (C.ang w s)*(κ.A/C.B w s))))
    · exact (continuousOn_const.mul (C.X_cont D hw)).sub
        (continuousOn_id.mul (C.Y_cont hw))
    intro s hs
    rw [interior_Icc] at hs
    have hs' := Ioo_subset_Ioc_self hs
    have hd := ((C.Xder D hw hs').const_mul 2).sub
      ((hasDerivAt_id' s).mul (C.Yder hw hs'))
    exact hd.hasDerivWithinAt
    intro s hs
    rw [interior_Icc] at hs
    have hs' := Ioo_subset_Ioc_self hs
    linarith only [C.slow hw hs']
  have h' := h (left_mem_Icc.mpr (C.time_pos hw).le) (Ioc_subset_Icc_self ht) ht.1.le
  simp only [C.X_start D hw] at h'
  rw [q,div_mul_eq_mul_div,div_le_iff₀ (C.X_pos D hw ht)]
  linarith only [h']

lemma q_der (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
    HasDerivAt (fun s => C.q D w s/C.B w s)
      (-κ.m*(κ.A/(C.B w t)^3)-(C.q D w t)^2/C.B w t) t := by
  have hx := C.X_pos D hw ht
  have hb := C.Bpos hw ht
  have hh := ((C.Yder hw ht).div (C.Xder D hw ht) hx.ne').div (C.Bder hw ht) hb.ne'
  convert hh using 1 <;> try rfl
  simp only [q,Pi.div_apply]
  field_simp
  linear_combination -κ.A * C.X D w t * C.X_eq D hw ht

def barrier {c : ℝ} (hw : 0 < w) (hc : 0 < c) :
    Barrier (c • C.g D w) κ w (C.time w) c (C.z*w) where
  pos := C.pos
  time := C.time_pos hw
  stop := C.time_stop hw
  scale := hc
  base := mul_nonneg C.base hw.le
  Z t := c • C.Z D w t
  T t := c • C.T D w t
  B := C.B w
  q := C.q D w
  size t ht := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (C.Zbound D hw ht) hc.le
  speed t _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,T,D.Tnorm,mul_one]
  curve _ ht := (C.Zder D hw ht).const_smul c
  edge t ht := by
    rw [real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    linear_combination c^2 * C.edge D hw (Ioc_subset_Icc_self ht)
  Bpos _ ht := C.Bpos hw ht
  Bsq _ ht := C.Bsq hw (Ioc_subset_Icc_self ht)
  Bder _ ht := C.Bder hw ht
  Tder t ht := by
    have h := (C.weighted_Tder D hw ht).const_smul c
    rw [smul_comm c (κ.A/(C.B w t)^3),smul_sub] at h
    change HasDerivAt (fun s => (C.B w s)⁻¹ • c • C.T D w s) _ _
    simp_rw [smul_comm _ c]
    exact h
  qbound _ ht := C.q_bound D hw ht
  qder _ ht := C.q_der D hw ht

def L (w : ℝ) := C.B w (C.time w)*(C.P*w)+(w-κ.a*C.time w)*(C.z*r*w)
def J (w : ℝ) := C.z*r*w/C.B w (C.time w)

lemma Lpos (hw : 0 < w) : 0 ≤ C.L w := by
  have hb := C.Bpos hw (t:=C.time w) ⟨C.time_pos hw,le_rfl⟩
  have ht := C.tangent
  have hz := C.base
  have hr := C.rpos
  have he := C.wt hw (t:=C.time w) le_rfl
  unfold L
  positivity
lemma Jpos (hw : 0 < w) : 0 ≤ C.J w :=
  div_nonneg (mul_nonneg (mul_nonneg C.base C.rpos.le) hw.le)
    (C.Bpos hw ⟨C.time_pos hw,le_rfl⟩).le

lemma end_vector (hw : 0 < w) :
    C.Z D w (C.time w)+d • C.g D w =
      C.L w • ((C.B w (C.time w))⁻¹ • C.T D w (C.time w))+
      C.J w • (C.g D w-κ.m • C.Z D w (C.time w)) := by
  have hb := C.Bpos hw (t:=C.time w) ⟨C.time_pos hw,le_rfl⟩
  rw [C.Z_end D hw,C.normal D hw (right_mem_Icc.mpr (C.time_pos hw).le),L,J]
  match_scalars <;> field_simp
  ring

lemma slope (hw : 0 < w) :
    C.L w*(C.q D w (C.time w)/C.B w (C.time w)) = 1+C.J w*κ.m := by
  have ht : C.time w ∈ Ioc (0:ℝ) (C.time w) := ⟨C.time_pos hw,le_rfl⟩
  have he := congrArg (fun u => ⟪u,D.u⟫) (C.end_vector D hw)
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left,C.gu,
    T,D.Tu] at he
  have hx := C.X_pos D hw ht
  have hb := C.Bpos hw ht
  unfold q
  field_simp at he ⊢
  unfold X Y
  linarith only [he]

lemma cancel (hw : 0 < w) :
    C.L w*primitive κ w (C.z*w) (C.time w) (C.B w (C.time w)) +
      C.J w*(-2*w*C.time w+κ.a*(C.time w)^2) = 0 := by
  have ht : C.time w ∈ Ioc (0:ℝ) (C.time w) := ⟨C.time_pos hw,le_rfl⟩
  have hb := C.Bpos hw ht
  have ha := C.pos
  have hA := κ.Apos
  rcases mul_eq_zero.mp C.flat with h|h
  · simp [primitive,J,h]
  have hp : C.P*w = w-κ.a*C.time w := by
    rw [C.final_w,C.end₂,h]
    have hpr : C.P = r := by linarith only [C.end₁,h]
    rw [hpr];ring
  have hr : r*w = w-κ.a*C.time w := by rw [C.final_w,C.end₂,h]; ring
  rw [L,J,hp,mul_assoc C.z r w,hr,primitive]
  field_simp
  linear_combination C.z*(w-κ.a*C.time w) * C.Bsq hw (Ioc_subset_Icc_self ht)

def terminal {c : ℝ} (hw : 0 < w) (hc : 0 < c) :
    (C.barrier D hw hc).EndData d where
  l := C.L w
  j := C.J w
  lp := C.Lpos hw
  jp := C.Jpos hw
  slope := C.slope D hw
  cancel := C.cancel hw
  vector := by
    change c • C.Z D w (C.time w) + d • c • C.g D w =
      C.L w • ((C.B w (C.time w))⁻¹ • c • C.T D w (C.time w))+
      C.J w • (c • C.g D w-κ.m • c • C.Z D w (C.time w))
    rw [smul_comm d c,← smul_add,C.end_vector D hw]
    module

#print axioms terminal
end PL01.Family.Pattern
