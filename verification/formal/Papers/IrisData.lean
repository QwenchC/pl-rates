import Papers.FlaxSigns
import Papers.HazelMajor
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' P T η D : ℝ}

namespace Plane
def settled (J : Guide) (W : ℕ → ℝ) (a : ℝ) :=
  let d := fun u => deriv (fun t => Expr.eval numeric (plug W (micro t) u 0) J.target) 0
  d 1-d 0≠0 ∧ a=(0-d 0)/(d 1-d 0)
def results (J : Guide) (W : ℕ → ℝ) (a b t : ℝ) :=
  J.need.read (fun i r => Expr.eval numeric (plug W r a b) (J.fn i)) t
lemma numbers {J : Guide} {W : ℕ → ℝ} (H : J.okay W) :
    ∃ a,(J.auto=true → settled J W a) ∧ (J.auto=false → 0≤a) ∧
      ∀ b∈Icc 0 (Expr.eval numeric W J.focus), ∀ t∈Icc (0:ℝ) 1, results J W a b t := by
  unfold settled results
  rw [numeric_eq]
  exact H
lemma simple {J : Guide} {W : ℕ → ℝ} (H : J.okay W) (h : J.focus=Expr.con 0 1) :
    ∃ a,(J.auto=true → settled J W a) ∧ (J.auto=false → 0≤a) ∧
      ∀ t∈Icc (0:ℝ) 1, results J W a 0 t := by
  obtain ⟨a,ha,hb,hc⟩ := numbers H
  exact ⟨a,ha,hb,hc 0 (by rw [h]; exact ⟨le_rfl,le_rfl⟩)⟩
end Plane

def compressedSag (v h k : ℝ) :=
  ((h-k)*(1/(1/(v*v)+k*k))-v*arctan (v*(h-k)/(1+v*v*h*k)))*(1/2)
lemma compressed_sag (hv : 0<v) (he : 0<1+v*v*h*k) :
    compressedSag v h k=sag v h k := by
  have ha := angle_shift (r:=v*k) (x:=v*h) (show 0<1+v*k*(v*h) by convert he using 1;ring)
  rw [compressedSag,sag,Pattern.angle,ha,add_sub_cancel_left,reach_sq hv]
  ring_nf

namespace Delta.Data
variable (Y : Data)
def cc := Y.d+2*Y.x
def stop := Y.cc-Y.S
def bound := Y.stop-Y.x
def energy := 1/Y.B+Y.t*Y.t
def height := Y.D*(Y.tau+Y.t)
def lin (u : ℝ) := Y.S+(2*u-Y.cc)*u
def sqy (u : ℝ) := Y.S+(u-Y.cc)*u
def cos (u : ℝ) := √(Y.sqy u/Y.lin u)
def top (u : ℝ) := (1-u/Y.lin u)/Y.cos u
def endT (u : ℝ) := √(Y.energy-1/Y.lin u)
def wid (u : ℝ) := 1/√(1/Y.lin u+1/Y.C)
def ang2 (u : ℝ) := (1-u)*(1-u)/Y.sqy u
def eta (u : ℝ) := 1+Y.ang2 u-Y.energy
def costG (u : ℝ) := Y.cos u*compressedSag (Y.wid u) (Y.top u) (Y.endT u)
def extra (u : ℝ) := Y.e*Y.e*(Y.stop-u)-Y.costG u
def angleDiv (u : ℝ) := Y.wid u/(1+Y.wid u*Y.wid u*Y.top u*Y.endT u)
def smallArc (u : ℝ) := (Y.top u-Y.endT u)*Y.angleDiv u
def factor (u : ℝ) :=
  let W := Y.wid u
  let Z := Y.angleDiv u
  let T := Y.endT u
  let H := Y.top u
  let a := Y.smallArc u
  Y.cos u*(W*(Z*Z*Z)*(H-T)*realPhi 1 (a*a)+Z*W*T*(1/(Y.energy+1/Y.C)))/
    (2*((H+T)*(H+T)))
def fp (t : ℝ) := Y.factor (Y.x+t*(1/6))
def hullP (t : ℝ) := t*(1/6)*(t*(1/6))*(1/16)-Y.fp t
def vals := args Y.e Y.v
lemma cc_eq : Y.cc=Y.c := by rw [cc,c,mul_comm]
end Delta.Data

end PL01.Family.TwoQuery.Slate
