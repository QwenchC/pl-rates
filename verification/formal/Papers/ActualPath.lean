import Papers.SmallSteps
/-! Match the three pieces in physical time; control the initial speed and final position. -/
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

lemma horizon : 1 ≤ clock h n ∧ clock h n ≤ 2 := by
  have h0 := H.hh
  unfold clock
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith [H.short]⟩

omit H in
lemma initial (ht : t ≤ L.d) : L.actual B R h t=L.front B ε h t := by
  rw [actual,ite_eq_left ht]

omit H in
lemma spot (hs : L.d ≤ t) (ht : t ≤ 1) : L.actual B R h t=L.middle B ε h t := by
  rcases hs.eq_or_lt with rfl|e
  · rw [Ready.initial (L:=L) (B:=B) (R:=R) (h:=h) le_rfl,front,div_self L.dpos.ne',one_smul,pivot,middle]
    congr 1 <;> linarith [L.length]
  rw [actual,ite_eq_right e.not_ge,ite_eq_left ht]

omit H in
lemma moving (ht : 1 ≤ t) : L.actual B R h t=L.polygon B R h ((t-1)/h) := by
  rcases ht.eq_or_lt with rfl|e
  · rw [Ready.spot (L:=L) (B:=B) (R:=R) (h:=h) L.dsmall.le le_rfl,middle,polygon,point,sub_self,zero_div]
    have hv (F : ℕ → ℝ) : blend F n 0=F 0 := by simpa using blend_at F (Nat.zero_le n)
    rw [hv,hv,R.startX,R.startY]
    congr 1 <;> ring
  rw [actual,ite_eq_right (L.dsmall.trans e).not_ge,ite_eq_right e.not_ge]

omit H in
lemma origin : L.actual B R h 0=0 := by rw [Ready.initial (L:=L) (B:=B) (R:=R) (h:=h) L.dpos.le,front,zero_div,zero_smul]

lemma goal_eq : L.actual B R h (clock h n)=L.goal B n ε h := by
  rw [Ready.moving (L:=L) (B:=B) (R:=R) (h:=h) H.horizon.1,show (clock h n-1)/h=n by unfold clock;field_simp [H.hh.ne'];ring,
    polygon,blend_tip,blend_tip,R.endX,R.endY,goal]

lemma pivot_norm : ‖L.pivot B ε h‖ ≤ 2*L.c+h^3*ε := by
  have hp := H.hh;have he := R.he;have hc := L.hc
  rw [pivot]
  apply (B.upper _ _).trans
  rw [abs_of_nonpos (by linarith [show 0≤h^3*ε by positivity] : -L.c-h^3*ε ≤ 0),
    abs_of_nonpos (neg_nonpos.mpr hc.le)]
  linarith

lemma start_lip (_hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L.d) :
    ‖L.actual B R h t-L.actual B R h s‖ ≤ t-s := by
  rw [Ready.initial (L:=L) (B:=B) (R:=R) (h:=h) ht,Ready.initial (L:=L) (B:=B) (R:=R) (h:=h) (hst.trans ht),front,front,← sub_smul,← sub_div,norm_smul,
    Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hst) L.dpos.le)]
  exact (mul_le_mul_of_nonneg_left (H.pivot_norm.trans H.thin)
    (div_nonneg (sub_nonneg.mpr hst) L.dpos.le)).trans_eq (div_mul_cancel₀ _ L.dpos.ne')
end Ready

end Layout

end PL01.Family.Interp.PlaneTest
