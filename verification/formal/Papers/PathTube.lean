import Papers.PathTravel
/-! Uniform distance to the straight reference controls all supporting contacts. -/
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

open CurveHull (base)

lemma near_beg (ht : t ∈ Icc (0:ℝ) 1) :
    ‖L.actual B R h t - base L.d B.e t‖ ≤ 2*L.c+h^3*ε := by
  rcases le_total t L.d with e|e
  · have he := L.dpos
    rw [Ready.initial (L:=L) (B:=B) (R:=R) (h:=h) e,base,max_eq_left (sub_nonpos.mpr e),zero_smul,sub_zero,front,norm_smul,
      Real.norm_of_nonneg (div_nonneg ht.1 he.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one he).mpr e)).trans H.pivot_norm
  have he : L.actual B R h t - base L.d B.e t=L.pivot B ε h := by
    rw [Ready.spot (L:=L) (B:=B) (R:=R) (h:=h) e ht.2,base,max_eq_right (sub_nonneg.mpr e),middle,pivot,L.length]
    unfold Axes.vec;module
  rw [he];exact H.pivot_norm

lemma tube (ht : t ∈ Icc (0:ℝ) 1) :
    ‖L.actual B R h t - base L.d0 B.e t‖ ≤ |L.d-L.d0|+2*L.c+h^3*ε := by
  have he : ‖base L.d B.e t-base L.d0 B.e t‖ ≤ |L.d-L.d0| := by
    rw [base,base,← sub_smul,norm_smul,Real.norm_eq_abs,B.l,mul_one]
    apply abs_le.mpr
    have h1 := le_abs_self (L.d-L.d0)
    have h2 := neg_le_abs (L.d-L.d0)
    have h3 := abs_nonneg (L.d-L.d0)
    rw [max_def,max_def]
    split_ifs <;> constructor <;> linarith
  apply (norm_sub_le_norm_sub_add_norm_sub _ (base L.d B.e t) _).trans
  linarith only [H.near_beg ht,he]

lemma near : CurveHull.Near L.d0 B.e L.δ (clock h n) (L.actual B R h) := by
  have hn : 0 ≤ h*n := mul_nonneg H.hh.le (Nat.cast_nonneg _)
  have hm : 0 ≤ |L.d-L.d0|+2*L.c+h^3*ε := by have := L.hc;have := H.hh;have := R.he;positivity
  refine ⟨H.horizon.1,by unfold clock;linarith [H.close],?_,?_⟩
  · intro s t _ hst ht
    have hi := ht.trans L.low.le
    rw [Ready.initial (L:=L) (B:=B) (R:=R) (h:=h) (by linarith : (s+t)/2 ≤ L.d),Ready.initial (L:=L) (B:=B) (R:=R) (h:=h) (hst.trans hi),Ready.initial (L:=L) (B:=B) (R:=R) (h:=h) hi,
      front,front,front]
    simp only [div_eq_mul_inv];module
  intro t ht
  rcases le_total t 1 with e|e
  · exact (H.tube ⟨ht.1,e⟩).trans (by linarith [H.close])
  have h1 := H.trail.moves _ _ zero_le_one e ht.2
  have h2 : ‖base L.d0 B.e 1-base L.d0 B.e t‖ ≤ t-1 := by
    rw [base,base,max_eq_right (sub_nonneg.mpr L.mid.2.le),
      max_eq_right (sub_nonneg.mpr (L.mid.2.le.trans e)),← sub_smul,norm_smul,Real.norm_eq_abs,
      B.l,mul_one,abs_of_nonpos (by linarith)]
    linarith
  have hu : t ≤ 1+h*n := ht.2
  apply (norm_sub_le_norm_sub_add_norm_sub _ (L.actual B R h 1) _).trans
  have h3 := norm_sub_le_norm_sub_add_norm_sub (L.actual B R h 1) (base L.d0 B.e 1) (base L.d0 B.e t)
  linarith only [H.tube (right_mem_Icc.mpr zero_le_one),H.close,h1,h2,h3,hu]

end Ready

end Layout

end PL01.Family.Interp.PlaneTest
