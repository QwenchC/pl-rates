import Papers.Moments
/-! Paper III. The exact perturbation includes Δh times u₂ times the (0,2) entry. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace TwoQuery.Dual
open Interp MeasureTheory
variable {a b t : ℝ}

variable {P T : Law a} {g : Data E} {Q d β δ Δ η : ℝ}


omit [CompleteSpace E] in
lemma gram_identity (P T : Law a) (g : Data E) :
    P.gram g + T.gram g =
      L P T 0 0*‖(g 0).g‖^2 + L P T 1 1*‖(g 1).g‖^2 + L P T 2 2*‖(g 2).g‖^2
      + 2*L P T 0 1*⟪(g 0).g,(g 1).g⟫ + 2*L P T 0 2*⟪(g 0).g,(g 2).g⟫
      + 2*L P T 1 2*⟪(g 1).g,(g 2).g⟫ := by
  simp only [Gauge.gram,Fin.sum_univ_three,L,real_inner_self_eq_norm_sq,
    real_inner_comm (g 0).g (g 1).g,real_inner_comm (g 0).g (g 2).g,
    real_inner_comm (g 1).g (g 2).g,P.symm 1 0,P.symm 2 0,P.symm 2 1,
    T.symm 1 0,T.symm 2 0,T.symm 2 1]
  ring

omit [CompleteSpace E] in
lemma Balance.form (H : Balance P T Q d β δ) (h : Probes g d β δ Δ η) :
    sumBill P T g = (g 2).val-Q*(g 0).val+displacement P T g Δ η +
      defect P T Q d*‖(g 0).g‖^2 := by
  have h1 := H.value g
  have h2 := H.place h
  have h3 := gram_identity P T g
  rw [H.ll,H.mm,H.out,H.adj,show L P T 2 2=1/2 by linarith only [H.rr]] at h3
  rw [sumBill,split_bill,split_bill,defect]
  rw [Site.rest,Site.rest] at h1
  linear_combination h1 + h2 - h3

structure Certificate (P T : Law a) (Q d β δ : ℝ) : Prop extends Balance P T Q d β δ where
  last : defect P T Q d = 0

omit [CompleteSpace E] in
theorem Balance.calibrate (H : Balance P T Q d β δ) (h : Probes g d β δ 0 0)
    (hg : ‖(g 0).g‖=1) (hq : (g 2).val=Q*(g 0).val) (hs : sumBill P T g = 0) :
    Certificate P T Q d β δ := by
  have he := H.form h
  simp [hs,hq,hg,displacement] at he
  exact ⟨H,he.symm⟩

def changeTerm (P T : Law a) (g : Data E) (Δ η : ℝ) :=
  Δ*(P.U 1*⟪(g 0).g,(g 1).g⟫-T.U 0*‖(g 0).g‖^2) - η*⟪(g 0).g,(g 2).g⟫

omit [CompleteSpace E] in
theorem Certificate.original (H : Certificate P T Q d β δ) (h : Probes g d β δ Δ η) :
    sumBill P T g = (g 2).val-Q*(g 0).val+changeTerm P T g Δ η +
      Δ*P.U 2*⟪(g 0).g,(g 2).g⟫ := by
  rw [H.form h,H.last,changeTerm,displacement]
  ring

omit [CompleteSpace E] in
theorem Certificate.corrected (H : Certificate P T Q d β δ)
    (h : Probes g d β δ Δ (η+Δ*P.U 2)) :
    sumBill P T g = (g 2).val-Q*(g 0).val+changeTerm P T g Δ η := by
  rw [H.original h,changeTerm,changeTerm]
  ring

end TwoQuery.Dual
end PL01.Family
