import Family.Bowed
/-! The sharp arc as two strongly curved graphs. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Choice

variable (κ : Param) (D : Axes E) {w t : ℝ}

def ξ (w t : ℝ) := -⟪(zig κ).Z D w t,D.e⟫
def υ (w t : ℝ) := (zig κ).X D w t
def curv (w : ℝ) := κ.A*M (starZ κ)^3/((zig κ).B w ((zig κ).time w))

lemma curv_pos (hw : 0 < w) : 0 < curv κ w :=
  div_pos (mul_pos κ.Apos (pow_pos (Mpos _) 3))
    ((zig κ).Bpos hw ⟨(zig κ).time_pos hw,le_rfl⟩)

lemma accel (hw : 0 < w) (ht : t ∈ Ioo 0 ((zig κ).time w)) {v : ℝ}
    (hv : 0 < v) (h : v ≤ 1/M (starZ κ)) :
    curv κ w*v ≤ κ.A/(zig κ).B w t/v^2 := by
  have hB : StrictMonoOn ((zig κ).B w) (Icc 0 ((zig κ).time w)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ((zig κ).Bcont _).continuousOn ?_
    intro s hs
    rw [interior_Icc] at hs
    have hu := Ioo_subset_Ioc_self hs
    rw [((zig κ).Bder hw hu).deriv]
    exact div_pos (mul_pos κ.Apos ((zig κ).wt hw hu.2)) ((zig κ).Bpos hw hu)
  exact speedRatio κ.Apos (Mpos _) ((zig κ).Bpos hw (Ioo_subset_Ioc_self ht))
    (hB.monotoneOn (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr ((zig κ).time_pos hw).le) ht.2.le)
    hv h

lemma trig (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) ((zig κ).time w)) :
    cos ((zig κ).ang w t) ∈ Ioc 0 (1/M (starZ κ)) ∧
    sin ((zig κ).ang w t) ∈ Ioc 0 (1/M (starZ κ)) := by
  have h0 := (zig κ).ang_mono hw |>.monotoneOn
    (left_mem_Icc.mpr ((zig κ).time_pos hw).le) ht ht.1
  have h1 := (zig κ).ang_mono hw |>.monotoneOn ht
    (right_mem_Icc.mpr ((zig κ).time_pos hw).le) ht.2
  have h := (zig κ).ang_mem hw ht
  have hl := (arctan_pos.mpr (star_spec κ).1).trans_le h.1
  have hu := h.2.trans_lt (zig κ).angle'
  refine ⟨⟨cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hu⟩,?_⟩,
    ⟨Real.sin_pos_of_pos_of_lt_pi hl (by linarith [pi_pos]),?_⟩⟩
  · rw [Pattern.ang_start _ hw] at h0
    exact (cos_le_cos_of_nonneg_of_le_pi (arctan_nonneg.mpr (star_spec κ).1.le)
      (by linarith [pi_pos]) h0).trans_eq (cos_arctan _)
  · rw [← (lastAngles κ hw).2]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by rw [Pattern.ang_end _ hw];exact (zig κ).angle'.le) h1

lemma ξder (hw : 0 < w) (ht : t ∈ Ioo 0 ((zig κ).time w)) :
    HasDerivAt (ξ κ D w) (cos ((zig κ).ang w t)) t := by
  have he (a : ℝ) : ⟪D.T a,D.e⟫= -cos a := by
    rw [Axes.T,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      D.en,real_inner_comm,D.eu]
    ring
  have h := (((zig κ).Zder D hw (Ioo_subset_Ioc_self ht)).inner ℝ (hasDerivAt_const t D.e)).neg
  rw [inner_zero_right,zero_add,Pattern.T,he,neg_neg] at h
  exact h
lemma ξcont (hw : 0 < w) : ContinuousOn (ξ κ D w) (Icc 0 ((zig κ).time w)) :=
  fun _ hs => (((zig κ).Zcont D hw hs.2).inner continuousAt_const).neg.continuousWithinAt

lemma trigCont (hw : 0 < w) : ContinuousOn ((zig κ).ang w) (Icc 0 ((zig κ).time w)) :=
  fun _ hs => ((zig κ).ang_cont hw hs.2).continuousWithinAt

def fromLeft (hw : 0 < w) : Bow ((zig κ).time w) (curv κ w) where
  x := ξ κ D w
  y := υ κ D w
  v t := cos ((zig κ).ang w t)
  ratio t := sin ((zig κ).ang w t)/cos ((zig κ).ang w t)
  xpos := (zig κ).time_pos hw
  slope := curv_pos κ hw
  cx := ξcont κ D hw
  cy := (zig κ).X_cont D hw
  cr := (Real.continuous_sin.comp_continuousOn (trigCont κ hw)).div
    (Real.continuous_cos.comp_continuousOn (trigCont κ hw)) (fun _ ht => (trig κ hw ht).1.1.ne')
  vx _ ht := (trig κ hw (Ioo_subset_Icc_self ht)).1.1
  xd _ := ξder κ D hw
  yd _ ht := by
    rw [mul_div_cancel₀ _ (trig κ hw (Ioo_subset_Icc_self ht)).1.1.ne']
    exact (zig κ).Xder D hw (Ioo_subset_Ioc_self ht)
  rd t ht := by
    have h := (trig κ hw (Ioo_subset_Icc_self ht)).1
    refine ⟨_,accel κ hw ht h.1 h.2,?_⟩
    have hd := (zig κ).ang_der hw (Ioo_subset_Ioc_self ht)
    convert hd.sin.div hd.cos h.1.ne' using 1 <;> try rfl
    congr 1
    linear_combination -(κ.A/(zig κ).B w t) * Real.sin_sq_add_cos_sq ((zig κ).ang w t)

def fromRight (hw : 0 < w) : Bow ((zig κ).time w) (curv κ w) where
  x := υ κ D w
  y t := -ξ κ D w t
  v t := sin ((zig κ).ang w t)
  ratio t := -cos ((zig κ).ang w t)/sin ((zig κ).ang w t)
  xpos := (zig κ).time_pos hw
  slope := curv_pos κ hw
  cx := (zig κ).X_cont D hw
  cy := (ξcont κ D hw).neg
  cr := (Real.continuous_cos.comp_continuousOn (trigCont κ hw)).neg.div
    (Real.continuous_sin.comp_continuousOn (trigCont κ hw)) (fun _ ht => (trig κ hw ht).2.1.ne')
  vx _ ht := (trig κ hw (Ioo_subset_Icc_self ht)).2.1
  xd _ ht := (zig κ).Xder D hw (Ioo_subset_Ioc_self ht)
  yd _ ht := by
    rw [mul_div_cancel₀ _ (trig κ hw (Ioo_subset_Icc_self ht)).2.1.ne']
    exact (ξder κ D hw ht).neg
  rd t ht := by
    have h := (trig κ hw (Ioo_subset_Icc_self ht)).2
    refine ⟨_,accel κ hw ht h.1 h.2,?_⟩
    have hd := (zig κ).ang_der hw (Ioo_subset_Ioc_self ht)
    convert hd.cos.neg.div hd.sin h.1.ne' using 1 <;> try rfl
    simp only [Pi.neg_apply]
    congr 1
    linear_combination -(κ.A/(zig κ).B w t) * Real.sin_sq_add_cos_sq ((zig κ).ang w t)

lemma origin (hw : 0 < w) : ξ κ D w 0=0 ∧ υ κ D w 0=0 :=
  ⟨by rw [ξ,Pattern.Z_start _ _ hw,inner_zero_left,neg_zero],(zig κ).X_start D hw⟩

lemma dest (hw : 0 < w) :
    ξ κ D w ((zig κ).time w)=κ.d*(M (starZ κ)*w) ∧
    υ κ D w ((zig κ).time w)=rho κ (starZ κ)*(M (starZ κ)*w) := by
  have h := (zig κ).upright (zig_cos κ) rfl D hw
  rw [Pattern.g,show (zig κ).z=starZ κ by rfl] at h
  change _ + κ.d • _ = _ at h
  rw [ξ,υ,Pattern.X,eq_sub_of_add_eq h,inner_sub_left,inner_sub_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    D.en,D.un,D.eu,real_inner_comm,D.eu]
  constructor <;> ring

lemma leftSlope (hw : 0 < w) : (fromLeft κ D hw).ratio 0=starZ κ := by
  change sin ((zig κ).ang w 0)/cos ((zig κ).ang w 0)=_
  rw [Pattern.ang_start _ hw,sin_arctan,cos_arctan]
  change (starZ κ/M (starZ κ))/(1/M (starZ κ))=_
  have hm := Mpos (starZ κ)
  field_simp

lemma rightSlope (hw : 0 < w) :
    (fromRight κ D hw).ratio ((zig κ).time w)= -starZ κ := by
  change -cos ((zig κ).ang w ((zig κ).time w))/sin ((zig κ).ang w ((zig κ).time w))=_
  rw [(lastAngles κ hw).1,(lastAngles κ hw).2]
  have hm := Mpos (starZ κ)
  field_simp

lemma fBend (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) ((zig κ).time w)) :
    curv κ w*(ξ κ D w t)^2 ≤ 2*(υ κ D w t-starZ κ*ξ κ D w t) := by
  have h := (fromLeft κ D hw).parabola (left_mem_Icc.mpr ((zig κ).time_pos hw).le) ht
  rw [leftSlope] at h
  change starZ κ*(ξ κ D w t-ξ κ D w 0)+curv κ w/2*(ξ κ D w t-ξ κ D w 0)^2 ≤
    υ κ D w t-υ κ D w 0 at h
  rw [(origin κ D hw).1,(origin κ D hw).2] at h
  linarith only [h]

lemma bBend (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) ((zig κ).time w)) :
    curv κ w*(rho κ (starZ κ)*(M (starZ κ)*w)-υ κ D w t)^2 ≤
      2*((κ.d*(M (starZ κ)*w)-ξ κ D w t)-starZ κ*(rho κ (starZ κ)*(M (starZ κ)*w)-υ κ D w t)) := by
  have h := (fromRight κ D hw).parabola (right_mem_Icc.mpr ((zig κ).time_pos hw).le) ht
  rw [rightSlope] at h
  dsimp only [fromRight] at h
  rw [(dest κ D hw).1,(dest κ D hw).2] at h
  linarith only [h]

lemma secant (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) ((zig κ).time w)) :
    υ κ D w t ≤ κ.seqC*ξ κ D w t := by
  have he : rho κ (starZ κ)*(M (starZ κ)*w)=κ.seqC*(κ.d*(M (starZ κ)*w)) := by
    rw [← mul_assoc κ.seqC,Param.seqC,div_mul_cancel₀ _ κ.dpos.ne']
  have h0 := (origin κ D hw)
  simpa only [fromLeft,h0.1,h0.2,sub_zero] using
    (fromLeft κ D hw).secant ht (c:=κ.seqC)
      (by dsimp only [fromLeft];rw [(dest κ D hw).1,(dest κ D hw).2,h0.1,h0.2,sub_zero,sub_zero,he])

#print axioms bBend
end Choice
end PL01.Family
