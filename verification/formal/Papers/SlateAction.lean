import Papers.SlateVisit
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}

def Patch.scaledReal (D : Patch A) (F : System) (s : ℝ) (v : Point A) : Point A :=
  fun i => D.r*v i-∑ j∈range A.n,D.row i.val j*
    Slate.extend (F.real A.n (D.time s) (D.realPoint s v)) j
namespace Visit
variable (V : Visit A) (D : Patch A)

lemma row (i j : ℕ) : Link V.atPoint (A.signed (D.mat i j))
    (fun _ => (D.row i j:ℂ)) (D.row i j) := by
  simp only [Patch.row,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast]
  exact V.atPoint.signed _
lemma term (F : System) (i j : ℕ) (hj : j<A.n) :
    Link V.atPoint (A.mul (A.signed (D.mat i j)) (D.runEq F j))
    (fun z => D.row i j*Slate.extend (D.residual F (V.p z) (V.u z)) j)
    (D.row i j*Slate.extend (F.real A.n (D.time V.s) (D.realPoint V.s V.v)) j) := by
  simp only [Slate.extend,hj,dite_true]
  exact (V.row D i j).mul (V.runEq D F ⟨j,hj⟩)
lemma scaled (F : System) (i : Fin A.n) :
    Link V.atPoint (D.checkRow F i.val)
      (fun z => D.scaled F (V.p z) (V.u z) i) (D.scaledReal F V.s V.v i) := by
  have h := Link.sum (n:=A.n)
    (V:=fun j => A.mul (A.signed (D.mat i.val j)) (D.runEq F j))
    (W:=fun z j => (D.row i.val j:ℂ)*Slate.extend (D.residual F (V.p z) (V.u z)) j)
    (R:=fun j => D.row i.val j*Slate.extend (F.real A.n (D.time V.s) (D.realPoint V.s V.v)) j)
    (V.term D F i.val)
  exact (V.adjust D i).sub h
end Visit

namespace Patch
variable {D : Patch A} {F : System}
structure Tested (D : Patch A) (F : System) : Prop where
  size : A.Small
  ok : D.test F=true

namespace Tested
variable (H : D.Tested F)
include H
lemma positive : 0<D.delta ∧ 0<D.width := of_decide_eq_true (Bool.and_eq_true_iff.mp H.ok).1
lemma radius_pos : 0<D.r := div_pos (by exact_mod_cast H.positive.1) A.up_real
lemma span_pos : 0<D.span := div_pos (by exact_mod_cast H.positive.2) A.up_real
lemma small (i : ℕ) (hi : i<A.n) :
    (D.checkRow F i).ok=true ∧ 8*A.total (D.checkRow F i)≤D.delta := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp H.ok).2 i (List.mem_range.mpr hi)
  simpa only [Patch.small,Bool.and_eq_true,decide_eq_true_eq] using h
lemma all (i : Fin A.n) : (D.checkRow F i.val).ok=true := (H.small i.val i.isLt).1
end Tested
end Patch

end PL01.Family.TwoQuery.Slate
