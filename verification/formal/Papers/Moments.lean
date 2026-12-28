import Papers.PathCost
/-! Paper III. Reduction of the two path integrals to nine scalar moment constraints.
The remaining diagonal moment may instead be obtained from a reference equality. -/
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

abbrev Law (a : ℝ) := Gauge (Fin 3) a
abbrev Data (E : Type*) := Fin 3 → Site E
variable {P T : Law a} {g : Data E} {Q d β δ Δ η : ℝ}

def L (P T : Law a) (i j : Fin 3) := P.L i j+T.L i j

structure Balance (P T : Law a) (Q d β δ : ℝ) : Prop where
  mass : P.U 2 + T.U 2 = 1
  second : P.U 1 + T.K = T.U 0 + T.U 2
  first : P.U 1 + P.U 2 - T.U 0 - P.K = Q
  ll : L P T 1 1 = P.U 1
  mm : 2*L P T 0 1 = d*P.U 1 - T.U 0
  rr : 2*L P T 2 2 = 1
  out : 2*L P T 1 2 = β - T.U 2
  adj : 2*L P T 0 2 = d*P.U 2 + δ

def defect (P T : Law a) (Q d : ℝ) := Q/2 - d*T.U 0 - L P T 0 0

structure Probes (g : Data E) (d β δ Δ η : ℝ) : Prop where
  first : (g 1).x=(g 0).x-(1+d+Δ) • (g 0).g
  last : (g 2).x=(g 1).x-β • (g 1).g-δ • (g 0).g+η • (g 0).g

def transfer (P : Law a) (g : Data E) (i : Fin 3) :=
  (∑ j, P.U j * ((g j).rest-(g i).rest)) + P.K*(g i).rest

def shift (P : Law a) (g : Data E) (i : Fin 3) :=
  ∑ j, P.U j * ⟪(g j).g,(g i).y-(g j).y⟫

def displacement (P T : Law a) (g : Data E) (Δ η : ℝ) :=
  Δ*(P.U 1*⟪(g 0).g,(g 1).g⟫-T.U 0*‖(g 0).g‖^2) + (Δ*P.U 2-η)*⟪(g 0).g,(g 2).g⟫

def sumBill (P T : Law a) (g : Data E) :=
  P.bill g (g 0).rest (g 0).y + T.bill g (g 1).rest (g 1).y

omit [CompleteSpace E] in
lemma split_bill (P : Law a) (g : Data E) (i : Fin 3) :
    P.bill g (g i).rest (g i).y = transfer P g i + shift P g i - P.gram g := by
  simp only [Gauge.bill,transfer,shift,Site.test,zero_div,zero_mul,sub_zero,Fin.sum_univ_three]
  ring

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma Balance.value (H : Balance P T Q d β δ) (g : Data E) :
    transfer P g 0+transfer T g 1 = (g 2).rest-Q*(g 0).rest := by
  simp only [transfer,Fin.sum_univ_three]
  linear_combination (g 2).rest * H.mass + (g 1).rest * H.second - (g 0).rest * H.first

omit [CompleteSpace E] in
lemma Balance.place (H : Balance P T Q d β δ) (h : Probes g d β δ Δ η) :
    shift P g 0 + shift T g 1 =
      -d*T.U 0*‖(g 0).g‖^2 + P.U 1*‖(g 1).g‖^2 + ‖(g 2).g‖^2
      + (d*P.U 1-T.U 0)*⟪(g 0).g,(g 1).g⟫ + (d*P.U 2+δ)*⟪(g 0).g,(g 2).g⟫
      + (β-T.U 2)*⟪(g 1).g,(g 2).g⟫ + displacement P T g Δ η := by
  have h1 : (g 0).y-(g 1).y = (d+Δ) • (g 0).g+(g 1).g := by
    rw [Site.y,Site.y,h.first]
    module
  have h2 : (g 1).y-(g 2).y = (δ-η) • (g 0).g+(β-1) • (g 1).g+(g 2).g := by
    rw [Site.y,Site.y,h.last]
    module
  have h3 : (g 0).y-(g 2).y = ((g 0).y-(g 1).y)+((g 1).y-(g 2).y) := by abel
  have h4 : (g 1).y-(g 0).y = -((g 0).y-(g 1).y) := by abel
  simp only [shift,Fin.sum_univ_three,sub_self,inner_zero_right,h3,h4,h1,h2,
    inner_neg_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (g 0).g (g 1).g,real_inner_comm (g 0).g (g 2).g,
    real_inner_comm (g 1).g (g 2).g,displacement]
  linear_combination ((δ-η)*⟪(g 0).g,(g 2).g⟫ + β*⟪(g 1).g,(g 2).g⟫
    + ‖(g 2).g‖^2) * H.mass

end TwoQuery.Dual
end PL01.Family
