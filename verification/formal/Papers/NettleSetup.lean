import Papers.MyrtleHead
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {t s u v x : ℝ} {b : Bool}
namespace Slide

def move (Y : Alpha.Data) (s t : ℝ) := Y.x-(0-(s+(Y.B-Y.x-s)*t))
def atX (Y : Alpha.Data) (x : ℝ) : Sample Y :=
  ⟨x,Y.B,Y.beta,Y.l,Y.t,Y.r2,Raw.loss Y,Y.S⟩
def node (Y : Alpha.Data) (x : ℝ) : Node := (atX Y x).node
def row (Y : Alpha.Data) (s t : ℝ) := atX Y (move Y s t)
def path (Y : Alpha.Data) (s t : ℝ) := node Y (move Y s t)
def act (Y : Alpha.Data) (s t : ℝ) := (path Y s t).paid (Y.row false)
lemma first (Y : Alpha.Data) (s : ℝ) : move Y s 0=Y.x+s := by rw [move];ring
lemma last (Y : Alpha.Data) (s : ℝ) : move Y s 1=Y.B := by rw [move];ring

def long (Y : Alpha.Data) (t : ℝ) := Y.x-(0-(Y.B-Y.x)*t)
def linear (Y : Alpha.Data) (t : ℝ) := atX Y (long Y t)
lemma long_eq (Y : Alpha.Data) : linear Y=row Y 0 := by
  funext t
  change atX Y (long Y t)=atX Y (move Y 0 t)
  rw [long,move];ring_nf

def charge (P : Sample Y) (m : ℝ) := 0≤ m-P.f₀ 0/Raw.a Y ∨ P.k≤Y.alpha ∧ 0≤ m
def sideTest (P : Sample Y) :=
  (P.near<0 ∨ charge P P.free) ∧ (0<P.near ∨ charge P P.release)
def proofA (Y : Alpha.Data) (b : Bool) :=
  ∀ t∈Icc (0:ℝ) 1,
    let P := row Y (Way.reachStep b) t
    (P.near<0 ∨ 0<P.merit 0 ∨ P.cap 0<0 ∧ 0<P.free) ∧
    (0<P.near ∨ 0<P.paid 0 ∨ P.cap 0<0 ∧ 0<P.release)
def proofG (Y : Alpha.Data) :=
  ∀ t∈Icc (0:ℝ) 1,
    let P := linear Y t
    (P.near<0 ∨ Plane.Rise (fun u => (linear Y u).free) t) ∧
    (0<P.near ∨ 0<P.release)
def proofB (Y : Alpha.Data) :=
  ∀ t∈Icc (0:ℝ) 1,
    let P := linear Y t
    (P.near<0 ∨ Plane.Rise (fun u => (linear Y u).merit 0) t ∨ P.cap 0<0 ∧ 0<P.free) ∧
    (0<P.near ∨ 0<P.paid 0 ∨ P.cap 0<0 ∧ 0<P.release)
end Slide

end PL01.Family.TwoQuery.Slate.Motion
