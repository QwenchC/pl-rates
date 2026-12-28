import Papers.ActualPath
/-! Global speed, terminal advance, and the radius constraint. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.PlaneTest
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c T K h ε δ r d x y : ℝ} {i j k n : ℕ}
open Ladder (long lat)
namespace Layout
variable (L : Layout a m) (B : Axes E)
variable (R : Repair L.b ε n j)

namespace Ready
variable {L : Layout a m} {B : Axes E} {R : Repair L.b ε n j} (H : L.Ready B R h)
include H


omit H in
lemma horizontal (hs : L.d ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Advance B (L.actual B R h s) (L.actual B R h t) s t := by
  have hi : L.actual B R h t-L.actual B R h s=(t-s) • B.e := by
    rw [Ready.spot (L:=L) (B:=B) (R:=R) (h:=h) (hs.trans hst) ht,Ready.spot (L:=L) (B:=B) (R:=R) (h:=h) hs (hst.trans ht),middle,middle]
    unfold Axes.vec;module
  rw [Advance,hi,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr hst),B.l]
  constructor <;> linarith

lemma quotient (hs : 1 ≤ s) (ht : s ≤ clock h n) : (s-1)/h ∈ Icc (0:ℝ) n :=
  ⟨div_nonneg (sub_nonneg.mpr hs) H.hh.le,(div_le_iff₀ H.hh).mpr (by unfold clock at ht;linarith)⟩

lemma back (s : ℝ) : clock h ((s-1)/h)=s := by unfold clock;field_simp [H.hh.ne'];ring

lemma final_leg (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ clock h n) :
    Advance B (L.actual B R h s) (L.actual B R h t) s t := by
  rw [Ready.moving (L:=L) (B:=B) (R:=R) (h:=h) hs,Ready.moving (L:=L) (B:=B) (R:=R) (h:=h) (hs.trans hst)]
  have hh := L.travel B R H.hh H.fast (H.quotient hs (hst.trans ht)).1
    (div_le_div_of_nonneg_right (by linarith : s-1≤t-1) H.hh.le) (H.quotient (hs.trans hst) ht).2
  rwa [H.back,H.back] at hh

lemma forward (hs : L.d ≤ s) (hst : s ≤ t) (ht : t ≤ clock h n) :
    Advance B (L.actual B R h s) (L.actual B R h t) s t := by
  rcases le_total t 1 with e|e
  · exact horizontal hs hst e
  rcases le_total 1 s with f|f
  · exact H.final_leg f hst ht
  exact (horizontal hs f le_rfl).trans (H.final_leg le_rfl e ht)

lemma trail : CurveHull.Trail a m (clock h n) (L.actual B R h) := by
  refine ⟨L.ha,L.hm,L.pos,zero_lt_one.trans_le H.horizon.1,Ready.origin (L:=L) (B:=B) (R:=R) (h:=h),?_⟩
  intro s t hs hst ht
  rcases le_total L.d s with e|e
  · exact (H.forward e hst ht).1
  rcases le_total t L.d with f|f
  · exact H.start_lip hs hst f
  apply (norm_sub_le_norm_sub_add_norm_sub _ (L.actual B R h L.d) _).trans
  linarith only [H.start_lip hs e le_rfl,(H.forward le_rfl f ht).1]

end Ready

end Layout

end PL01.Family.Interp.PlaneTest
