import Papers.SignsOver
/-! Pseudo-remainder with a square multiplier. No division in the coefficient ring. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}
open scoped Classical
universe u v
variable {α : Type u} {β : Type v} {R : Subring (α → ℝ)} {A B : Polynomial R} {s w : α}

def reduction (A B : R[X]) :=
  C (A.leadingCoeff^2)*B.eraseLead+
    C (-(A.leadingCoeff*B.leadingCoeff))*(X^(B.natDegree-A.natDegree)*A.eraseLead)

lemma reduction_lt (ha : 0<A.natDegree) (hab : A.natDegree ≤ B.natDegree) :
    (reduction A B).natDegree<B.natDegree := by
  refine (natDegree_add_le _ _).trans_lt (max_lt
    ((natDegree_C_mul_le _ _).trans_lt (lower (ha.trans_le hab)))
    ((natDegree_C_mul_le _ _).trans_lt (natDegree_mul_le.trans_lt ?_)))
  have h := lower ha
  have hh := natDegree_X_pow_le (R:=R) (B.natDegree-A.natDegree)
  omega

lemma reduction_eq (hab : A.natDegree ≤ B.natDegree) :
    reduction A B=C (A.leadingCoeff^2)*B+
      (C (-(A.leadingCoeff*B.leadingCoeff))*X^(B.natDegree-A.natDegree))*A := by
  have ha := A.eraseLead_add_C_mul_X_pow
  have hb := B.eraseLead_add_C_mul_X_pow
  rw [reduction,show B.eraseLead=B-C B.leadingCoeff*X^B.natDegree from eq_sub_of_add_eq hb]
  rw [show A.eraseLead=A-C A.leadingCoeff*X^A.natDegree from eq_sub_of_add_eq ha]
  have hx : (X:R[X])^B.natDegree=X^(B.natDegree-A.natDegree)*X^A.natDegree :=
    by rw [← pow_add,Nat.sub_add_cancel hab]
  rw [hx,map_neg,map_pow,map_mul]
  ring

lemma reduction_index (hab : A.natDegree ≤ B.natDegree)
    (h : atPoint R s A.leadingCoeff ≠ 0) :
    index (atVar s A) (atVar s (reduction A B))=index (atVar s A) (atVar s B) := by
  have he : atVar s (C (A.leadingCoeff^2))=C (atPoint R s A.leadingCoeff ^ 2) := by
    change Polynomial.map (atPoint R s) _=_
    rw [Polynomial.map_C,map_pow]
  rw [reduction_eq hab,map_add,map_mul,map_mul _ _ A,he,
    index_move (sq_pos_of_ne_zero h)]

end PL01.Family.RealSigns
