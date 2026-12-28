import Papers.FaceEnergy
/-! Highest contact and a sufficient two-contact test in the nonconvex case. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.CurveHull
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c p T K : ℝ} {S : Set (E × ℝ)} {P g x y z : E}
variable {w r : E × ℝ} {X : ℝ → E}

namespace Trail
variable (D : Trail a m T X)
include D


lemma last (hw : w ∈ body a m T X) (hmin : ∀ r ∈ body a m T X, offset P w ≤ offset P r) :
    ∃ t, Contact a m T X P t ∧ offset P (gen a m X t)=offset P w ∧
      ∀ s ∈ Icc (0:ℝ) T, offset P (gen a m X s)=offset P w → s ≤ t := by
  have hc : Continuous (offset P) := by unfold offset form;fun_prop
  have hi := isClosed_Icc.isClosed_eq (hc.comp_continuousOn D.gen_cont)
    (continuousOn_const (c:=offset P w))
  have hk := isCompact_Icc.of_isClosed_subset hi (fun _ h => h.1)
  obtain ⟨s,hs,he,_⟩ := D.pick hw hmin 0
  obtain ⟨t,⟨ht,h⟩,hmax⟩ := hk.exists_isGreatest ⟨s,hs,he⟩
  exact ⟨t,at_knot hmin ht h,h,fun _ hi e => hmax ⟨hi,e⟩⟩

lemma positive (hw : w ∈ body a m T X)
    (hmin : ∀ r ∈ body a m T X, offset P w ≤ offset P r) (hm : 0 < m)
    (hp : ‖P‖ ≤ (m+√(a*(a+m)))*T) (safe : Safe a m T X) : 0 ≤ gap a m P w := by
  obtain ⟨t,ht,he,hmax⟩ := D.last hw hmin
  have hn : 0 ≤ gap a m P (gen a m X t) := sub_nonneg.mpr (D.single_pl ht)
  obtain ⟨s,hs,hf,hg⟩ := D.pick hw hmin (P-m • X t)
  have hh := safe P hm hp s t (at_knot hmin hs hf) ht (hmax s hs hf)
  have h := offset_gap P m (gen a m X t) (gen a m X s)
  rw [he,hf,sub_self,gen_energy,gen_energy] at h
  simp only [gen] at h
  rw [norm_sub_rev (X s)] at h
  have hi : ⟪P-m • X t,w.1-X t⟫ ≤ 0 := by
    rw [show w.1-X t=(w.1-X s)+(X s-X t) by abel,inner_add_right]
    linarith only [hh,h,hg]
  apply hn.trans
  apply sub_nonneg.mp
  rw [difference he.symm]
  exact mul_nonneg D.pos.le (sub_nonneg.mpr
    ((mul_nonpos_of_nonneg_of_nonpos two_pos.le hi).trans (mul_nonneg hm.le (sq_nonneg _))))

lemma cap (hm : 0 < m) (hw : w ∈ body a m T X)
    (hf : ‖g‖^2 < 2*a*energy m w) :
    ‖g+m • w.1‖ ≤ (m+√(a*(a+m)))*T := by
  have ht := D.ht
  have hu := D.high hm hw
  have hw' : ‖w.1‖ ≤ T := by
    apply le_of_sq_le_sq _ ht.le
    apply le_of_mul_le_mul_left _ D.pos
    have he := D.lower_bound hw
    unfold energy at he;linarith
  have hg : ‖g‖ ≤ √(a*(a+m))*T := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (mul_pos D.ha D.pos).le]
    have hwe : energy m w ≤ (a+m)*T^2/2 :=
      (sub_le_self _ (mul_nonneg (by positivity) (sq_nonneg _))).trans hu
    linarith only [hf,mul_le_mul_of_nonneg_left hwe D.ha.le]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg hm.le]
  linarith only [hg,mul_le_mul_of_nonneg_left hw' hm.le]

theorem gradient_bound (safe : Safe a m T X) (hw : w ∈ body a m T X)
    (hs : Support (body a m T X) m w g) : 2*a*energy m w ≤ ‖g‖^2 := by
  by_contra! h
  have hi := supporting_iff.mp hs
  have he : 0 ≤ gap a m (g+m • w.1) w := by
    rcases le_or_gt m 0 with hm|hm
    · exact D.nonpos hw hi hm
    exact D.positive hw hi hm (D.cap hm hw h) safe
  rw [gap,add_sub_cancel_right] at he
  exact h.not_ge (sub_nonneg.mp he)

end Trail

end PL01.Family.Interp.CurveHull
