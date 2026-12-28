import Papers.Master
/-! Paper III. Diagnostic for the signed-slack assertion as typeset.
A one-dimensional pair of zero-radius paths suffices whenever u₂ is positive.
These data need not be feasible, exactly as allowed by the signed-slack lemma. -/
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


def flatData (d δ Δ : ℝ) : Data ℝ :=
  ![⟨0,1/2,1⟩,⟨-(1+d+Δ),0,0⟩,⟨-(1+d+Δ)-δ,1/2,1⟩]

lemma flat_probes (d β δ Δ : ℝ) : Probes (flatData d δ Δ) d β δ Δ 0 := by
  constructor <;> simp [flatData]

lemma flat_travel (d δ Δ : ℝ) (i : Fin 3) :
    Travel a (flatData d δ Δ i) (fun _ => (flatData d δ Δ i).y) := by
  refine ⟨?_,rfl,Site.radius_nn _ _,?_⟩
  · fin_cases i <;> norm_num [flatData,Site.rest]
  · intro u _ v _
    rw [sub_self,norm_zero]
    exact mul_nonneg (abs_nonneg _) (Site.radius_nn _ _)

/-- For a constant path, the displayed squared error involves precisely the
Gram cost. The convention at a zero denominator agrees with real division. -/
def constantCharge (P : Law a) (g : Data E) (i : Fin 3) :=
  P.walls g (g i).rest (fun _ => (g i).y) + P.gram g

omit [CompleteSpace E] in
lemma constant_cost {i : Fin 3} (P : Law a) (hr : (g i).rest = 0) :
    charge P g i (fun _ => (g i).y) = constantCharge P g i := by
  rw [charge,constantCharge,← P.integral_quadratic g]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  have hz (j : Fin 3) : deriv (plane (g j) (fun _ => (g i).y)) u = 0 := by
    change deriv (fun _ : ℝ => (g j).test 0 (g i).y) u = 0
    simp
  simp [Gauge.rest,hr,Gauge.power,hz]

theorem counterexample (H : Certificate P T Q d β δ) (hu : 0<P.U 2) (hΔ : Δ<0) :
    ∃ (g : Data ℝ), Probes g d β δ Δ 0 ∧
      Travel a (g 0) (fun _ => (g 0).y) ∧ Travel a (g 1) (fun _ => (g 1).y) ∧
      (g 0).rest = 0 ∧ (g 1).rest = 0 ∧
      -constantCharge P g 0 - constantCharge T g 1 <
        (g 2).val-Q*(g 0).val+changeTerm P T g Δ 0 := by
  let g := flatData d δ Δ
  have h0 : (g 0).rest=0 := by norm_num [g,flatData,Site.rest]
  have h1 : (g 1).rest=0 := by norm_num [g,flatData,Site.rest]
  have h2 : ⟪(g 0).g,(g 2).g⟫=1 := by change ⟪(1:ℝ),(1:ℝ)⟫=1;norm_num
  have hx := flat_travel (a:=a) d δ Δ 0
  have hy := flat_travel (a:=a) d δ Δ 1
  have hp := flat_probes d β δ Δ
  refine ⟨g,hp,hx,hy,h0,h1,?_⟩
  have he := H.original hp
  rw [sumBill,travel_bill P g hx,travel_bill T g hy,constant_cost P h0,constant_cost T h1,h2] at he
  linarith only [he,mul_neg_of_neg_of_pos hΔ hu]

omit [CompleteSpace E] in
lemma disappears (H : Certificate P T Q d β δ) (h : Probes g d β δ Δ η)
    (hs : Δ=0 ∨ P.U 2=0 ∨ ⟪(g 0).g,(g 2).g⟫=0) :
    sumBill P T g = (g 2).val-Q*(g 0).val+changeTerm P T g Δ η := by
  rw [H.original h]
  rcases hs with hs|hs|hs <;> simp [hs]

end TwoQuery.Dual
end PL01.Family
