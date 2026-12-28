import Papers.QuartzMerit
import Papers.PinePath
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion.High
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def oldT (Y : Upper.Data) :=
  let w := Y.e
  let x := w*w*Y.X/Y.B
  let y := w*w*w
  let z := Y.X*Y.K
  z/(Y.Z*√((1-x*x)-y*y*(z*z)))
lemma oldT_eq (Y : Upper.Data) : oldT Y=Y.T := by
  rw [Y.expose_T,oldT,Upper.Data.namedT];ring_nf

def make (Y : Upper.Data) (x v t : ℝ) : Arc := ⟨Y.e,x,Y.B,Y.Z,Y.U,Y.K,v,t⟩
def start (Y : Upper.Data) := make Y (Y.e*Y.X) Y.V (oldT Y)
def dist (Y : Upper.Data) (r : Bool) (t : ℝ) :=
  if r then 0-19/100*t else (Y.B*Y.B-Y.e*Y.X)*t
def loc (Y : Upper.Data) (r : Bool) (t : ℝ) := Y.e*Y.X+dist Y r t
def mass (Y : Upper.Data) (r : Bool) (a t : ℝ) :=
  let d := dist Y r t
  Y.V+d*(a+3*d)
def swing (Y : Upper.Data) (r : Bool) (a b t : ℝ) :=
  make Y (loc Y r t) (mass Y r a t) b
def fixed (Y : Upper.Data) (r : Bool) (a t : ℝ) := swing Y r a (oldT Y) t
def value (Y : Upper.Data) (r : Bool) (a t : ℝ) := (fixed Y r a t).balance
def profit (Y : Upper.Data) (r : Bool) (a t : ℝ) :=
  (fixed Y r a t).merit-(start Y).merit

def coded (Y : Upper.Data) (r : Bool) (a b t : ℝ) :=
  let A := fixed Y r a t
  let z := Y.e*A.X/Y.B
  let h := A.tau-Y.e*oldT Y
  0<19/100-Y.e*Y.X ∧ 0<1-z*z ∧ 0<1-A.x ∧ 0<A.V ∧
    0<A.L0-Y.e*Y.e*Y.U ∧ 0<1-Y.e*Y.e*(Y.e*Y.e)*A.V*Y.Z ∧
    Plane.Rise (value Y r a) t ∧ (h<0 ∨ Plane.Rise (profit Y r a) t) ∧
      (0<h ∨ 0<(swing Y r a b t).merit-(start Y).merit)

structure Record (Y : Upper.Data) (r : Bool) (a : ℝ) : Prop where
  lock : Chosen (value Y r) a
  info : ∀ b∈Icc 0 (oldT Y),∀ t∈Icc (0:ℝ) 1,coded Y r a b t
  series : ∀ t∈Icc (0:ℝ) 1,(fixed Y r a t).Series
  small : ∀ t∈Icc (0:ℝ) 1,(fixed Y r a t).Small
  extra : (start Y).Small

end PL01.Family.TwoQuery.Slate.Motion.High
