import Family.Repeat
/-! Propagate any support between the two end normals to the whole infinite chain. -/
open Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : Param} {r d w : ℝ}

lemma Segments.propagate (C : Segments E κ r) {i : ℕ} {u : E × ℝ} {q : E}
    (h : IsMinOn (score κ q) (C.block i) u)
    (h0 : Forward C.V (q-C.q i)) (h1 : Forward C.V (C.q (i+1)-q)) :
    IsMinOn (score κ q) C.K u := by
  apply IsMinOn.closure _ (score_cont _ _).continuousOn
  apply isMinOn_iff.mpr
  intro y hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  rcases lt_trichotomy j i with hv|hv|hv
  · have hs := score_swap (κ:=κ) ((C.aligned_between hj (C.left i) hv).2 _ h0)
    have ht := isMinOn_iff.mp (C.contact i) y (subset_closure (mem_iUnion.mpr ⟨j,hj⟩))
    linarith only [hs,ht,isMinOn_iff.mp h _ (C.left i)]
  · exact isMinOn_iff.mp h _ (hv ▸ hj)
  have hs := score_swap (κ:=κ) ((C.aligned_between (C.right i) hj hv).2 _ h1)
  have ht := isMinOn_iff.mp (C.contact (i+1)) y (subset_closure (mem_iUnion.mpr ⟨j,hj⟩))
  linarith only [hs,ht,isMinOn_iff.mp h _ (C.right i)]

namespace Pattern
variable (C : Pattern κ d r) (D : Axes E) (x : E) (hw : 0 < w)

def middle (w t : ℝ) := C.q0 D x w + (κ.A*t) • C.lastT D

lemma mid_lower {t : ℝ} (ht : 0 ≤ t) :
    Forward (C.sector D) (C.middle D x w t - C.q0 D x w) := by
  intro v hv
  rw [middle,add_sub_cancel_left,real_inner_smul_left]
  exact mul_nonneg (mul_nonneg κ.Apos.le ht) (C.sector_forward D (C.in_sector_end D) v hv)

include hw in
lemma mid_upper {t : ℝ} (ht : t ≤ C.Δ*w) :
    Forward (C.sector D) (C.q1 D x w - C.middle D x w t) := by
  intro v hv
  rw [middle,← sub_sub,C.change_slope D x hw]
  rw [inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left]
  have hb := C.Bpos hw (t:=C.time w) ⟨C.time_pos hw,le_rfl⟩
  have hz := C.base
  have hr := C.rpos
  have h1 := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ C.B w (C.time w)+C.z*(r*w) by positivity) (C.sector_normal D hv)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht κ.Apos.le)
    (C.sector_forward D (C.in_sector_end D) _ hv)
  unfold lastN lastT
  linarith only [h1,h2]

lemma mid_score (t s : ℝ) :
    score κ (C.middle D x w t) ((C.line D x hw).sample t) ≤
      score κ (C.middle D x w t) ((C.line D x hw).sample s) := by
  have h := C.line_score D x hw (C.middle D x w t) t
  have h' := C.line_score D x hw (C.middle D x w t) s
  have he : ⟪C.middle D x w t-C.q0 D x w,C.lastT D⟫=κ.A*t := by
    rw [middle,add_sub_cancel_left,real_inner_smul_left,C.last_unit,mul_one]
  rw [he] at h h'
  linarith only [h,h',mul_nonneg κ.Apos.le (sq_nonneg (s-t))]

lemma local_support {u : E × ℝ} (hu : u ∈ (C.block D x hw).graph) :
    ∃ q, IsMinOn (score κ q) (C.block D x hw).graph u ∧
      Forward (C.sector D) (q-C.q0 D x w) ∧ Forward (C.sector D) (C.q1 D x w-q) := by
  rcases hu with ha|⟨t,ht,rfl⟩
  · refine ⟨C.q0 D x w,isMinOn_iff.mpr (fun _ h =>
      (C.arc_score D x hw ha).le.trans (C.score_start D x hw h)),?_,C.forward D x hw⟩
    intro s _
    simp
  refine ⟨C.middle D x w t,isMinOn_iff.mpr ?_,C.mid_lower D x ht.1,C.mid_upper D x hw ht.2⟩
  intro v hv
  rcases hv with hv|⟨s,_,rfl⟩
  · have ha := (C.arc D x hw).align hv (C.arc D x hw).right ((C.arc D x hw).between hv).1
    have hb := score_swap (κ:=κ) (ha.2 _ (C.mid_lower D x (w:=w) ht.1))
    have hc := C.mid_score D x hw t 0
    have hj : (C.arc D x hw).sample (C.arc D x hw).time=(C.line D x hw).sample 0 :=
      (C.block D x hw).join
    rw [← hj] at hc
    rw [C.arc_score D x hw (C.arc D x hw).right,C.arc_score D x hw hv] at hb
    change score κ _ ((C.line D x hw).sample t) ≤ _
    linarith only [hc,hb]
  exact C.mid_score D x hw t s
end Pattern

end PL01.Family
