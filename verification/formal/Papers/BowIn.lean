import Papers.ObliquePrice
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)

open Choice
def ξ (w t : ℝ) := -⟪O.C.Z D w t,D.e⟫
def υ (w t : ℝ) := O.C.X D w t
def curv (w : ℝ) := κ'.A*M O.C.z^3/(O.C.B w (O.C.time w))

lemma curv_pos (hw : 0 < w) : 0 < curv O w :=
  div_pos (mul_pos κ'.Apos (pow_pos (Mpos _) 3))
    (O.C.Bpos hw ⟨O.C.time_pos hw,le_rfl⟩)

lemma accel (hw : 0 < w) (ht : t ∈ Ioo 0 (O.C.time w)) {v : ℝ}
    (hv : 0 < v) (h : v ≤ 1/M O.C.z) :
    curv O w*v ≤ κ'.A/O.C.B w t/v^2 := by
  have hB : StrictMonoOn (O.C.B w) (Icc 0 (O.C.time w)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (O.C.Bcont _).continuousOn ?_
    intro s hs
    rw [interior_Icc] at hs
    have hu := Ioo_subset_Ioc_self hs
    rw [(O.C.Bder hw hu).deriv]
    exact div_pos (mul_pos κ'.Apos (O.C.wt hw hu.2)) (O.C.Bpos hw hu)
  exact speedRatio κ'.Apos (Mpos _) (O.C.Bpos hw (Ioo_subset_Ioc_self ht))
    (hB.monotoneOn (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr (O.C.time_pos hw).le) ht.2.le)
    hv h

lemma angle_range {u : ℝ} (hu : u∈Icc (arctan O.C.z) (Family.angle κ' O.C.z O.C.v)) :
    cos u∈Ioc 0 (1/M O.C.z) := by
  have h := (arctan_pos.mpr O.hz).trans_le hu.1
  have hv := hu.2.trans_lt O.C.angle'
  exact ⟨cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hv⟩,
    (cos_le_cos_of_nonneg_of_le_pi (arctan_nonneg.mpr O.hz.le)
      (by linarith [pi_pos]) hu.1).trans_eq (cos_arctan _)⟩

lemma trig (hw : 0<w) (ht : t∈Icc (0:ℝ) (O.C.time w)) :
    cos (O.C.ang w t)∈Ioc 0 (1/M O.C.z) := O.angle_range (O.C.ang_mem hw ht)

lemma ξder (hw : 0 < w) (ht : t ∈ Ioo 0 (O.C.time w)) :
    HasDerivAt (ξ O D w) (cos (O.C.ang w t)) t := by
  have he (a : ℝ) : ⟪D.T a,D.e⟫= -cos a := by
    rw [Axes.T,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      D.en,real_inner_comm,D.eu]
    ring
  have h := ((O.C.Zder D hw (Ioo_subset_Ioc_self ht)).inner ℝ (hasDerivAt_const t D.e)).neg
  rw [inner_zero_right,zero_add,Pattern.T,he,neg_neg] at h
  exact h
lemma ξcont (hw : 0 < w) : ContinuousOn (ξ O D w) (Icc 0 (O.C.time w)) :=
  fun _ hs => ((O.C.Zcont D hw hs.2).inner continuousAt_const).neg.continuousWithinAt

lemma trigCont (hw : 0 < w) : ContinuousOn (O.C.ang w) (Icc 0 (O.C.time w)) :=
  fun _ hs => (O.C.ang_cont hw hs.2).continuousWithinAt

def fromLeft (hw : 0 < w) : Bow (O.C.time w) (curv O w) where
  x := ξ O D w
  y := υ O D w
  v t := cos (O.C.ang w t)
  ratio t := sin (O.C.ang w t)/cos (O.C.ang w t)
  xpos := O.C.time_pos hw
  slope := curv_pos O hw
  cx := ξcont O D hw
  cy := O.C.X_cont D hw
  cr := (Real.continuous_sin.comp_continuousOn (trigCont O hw)).div
    (Real.continuous_cos.comp_continuousOn (trigCont O hw)) (fun _ ht => (trig O hw ht).1.ne')
  vx _ ht := (trig O hw (Ioo_subset_Icc_self ht)).1
  xd _ := ξder O D hw
  yd _ ht := by
    rw [mul_div_cancel₀ _ (trig O hw (Ioo_subset_Icc_self ht)).1.ne']
    exact O.C.Xder D hw (Ioo_subset_Ioc_self ht)
  rd t ht := by
    have h := (trig O hw (Ioo_subset_Icc_self ht))
    refine ⟨_,accel O hw ht h.1 h.2,?_⟩
    have hd := O.C.ang_der hw (Ioo_subset_Ioc_self ht)
    convert hd.sin.div hd.cos h.1.ne' using 1 <;> try rfl
    congr 1
    linear_combination -(κ'.A/O.C.B w t) * Real.sin_sq_add_cos_sq (O.C.ang w t)

lemma origin (hw : 0 < w) : ξ O D w 0=0 ∧ υ O D w 0=0 :=
  ⟨by rw [ξ,Pattern.Z_start _ _ hw,inner_zero_left,neg_zero],O.C.X_start D hw⟩

lemma leftSlope (hw : 0 < w) : (fromLeft O D hw).ratio 0=O.C.z := by
  change sin (O.C.ang w 0)/cos (O.C.ang w 0)=_
  rw [Pattern.ang_start _ hw,sin_arctan,cos_arctan]
  change (O.C.z/M O.C.z)/(1/M O.C.z)=_
  have hm := Mpos O.C.z
  field_simp

lemma fBend (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) (O.C.time w)) :
    curv O w*(ξ O D w t)^2 ≤ 2*(υ O D w t-O.C.z*ξ O D w t) := by
  have h := (fromLeft O D hw).parabola (left_mem_Icc.mpr (O.C.time_pos hw).le) ht
  rw [leftSlope] at h
  change O.C.z*(ξ O D w t-ξ O D w 0)+curv O w/2*(ξ O D w t-ξ O D w 0)^2 ≤
    υ O D w t-υ O D w 0 at h
  rw [(origin O D hw).1,(origin O D hw).2] at h
  linarith only [h]


end Orbit

end Relative.ScalePath
end PL01.Family
