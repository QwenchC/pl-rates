import Papers.SlateDyad
import Papers.SlateVector
import Papers.SlateBranch
import Papers.SlateNonsingular
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}

abbrev State (A : Grid) := Fin A.n → ℂ
abbrev Point (A : Grid) := Fin A.n → ℝ
abbrev System := ℕ → Expr

def lift (v : Point A) : State A := fun i => (v i:ℂ)
def showReal (u : State A) : Point A := fun i => (u i).re

structure Patch (A : Grid) where
  mid : ℕ
  width : ℕ
  delta : ℕ
  pred : ℕ → ℕ
  mat : ℕ → ℕ → ℤ
  hints : Supply

namespace Patch
variable (D : Patch A)
def r := A.real D.delta
def center := A.real D.mid
def span := A.real D.width
def time (s : ℝ) := D.center+D.span*s
def localTime (z : ℂ) := (D.center:ℂ)+D.span*z
def main (z : ℂ) : State A := fun i => A.predict (D.pred i.val) z
def point (z : ℂ) (u : State A) : State A := fun i => D.main z i+D.r*u i
def realPoint (s : ℝ) (v : Point A) : Point A :=
  fun i => (D.main s i).re+D.r*v i
def row (i j : ℕ) : ℝ := (D.mat i j:ℝ)/A.unit
def M : State A →ₗ[ℂ] State A where
  toFun v i := ∑ j∈range A.n,(D.row i.val j:ℂ)*Slate.extend v j
  map_add' x y := by
    funext i
    rw [Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    simp only [Slate.extend,mem_range.mp hj,dite_true,Pi.add_apply,mul_add]
  map_smul' c x := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro j hj
    simp only [Slate.extend,mem_range.mp hj,dite_true,Pi.smul_apply,smul_eq_mul]
    ring

def residual (F : System) (z : ℂ) (u : State A) : State A :=
  fun i => (F i.val).curve D.hints (args (D.localTime z) (D.point z u))
def scaled (F : System) (z : ℂ) (u : State A) : State A :=
  fun i => D.r*u i-D.M (D.residual F z u) i
def improve (F : System) (z : ℂ) (u : State A) : State A :=
  (D.r:ℂ)⁻¹ • D.scaled F z u

def timeJet := A.add (A.fixed D.mid) (A.mul (A.fixed D.width) A.clock)
def adjust (i : ℕ) := A.mul (A.fixed D.delta) (A.axis i)
def input : ℕ → Jet
  | 0 => D.timeJet
  | i+1 => if i<A.n then A.add (A.base (D.pred i) 0) (D.adjust i) else A.nat 0
def runEq (F : System) (i : ℕ) := (F i).check A D.hints D.input
def checkRow (F : System) (i : ℕ) :=
  A.sub (D.adjust i) (A.sum (fun j => A.mul (A.signed (D.mat i j)) (D.runEq F j)) A.n)
def small (F : System) (i : ℕ) : Bool :=
  let e := D.checkRow F i
  e.ok && decide (8*A.total e≤D.delta)
def test (F : System) : Bool :=
  decide (0<D.delta ∧ 0<D.width) && (List.range A.n).all (D.small F)
end Patch

def System.real (F : System) (n : ℕ) (s : ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  (F i.val).real (args s x)

end PL01.Family.TwoQuery.Slate
