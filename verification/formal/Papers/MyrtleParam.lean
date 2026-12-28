import Papers.MyrtleAccept
import Papers.MyrtleInverse
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}

structure LocalParam where
  shift : ℝ
  u : ℝ
  v : ℝ

namespace LocalParam
variable (R : LocalParam) (Y : Alpha.Data)
def x := Y.x-R.shift
def angle := Ratio.denom R.u R.v
def B := 2*Raw.q Y*R.v/R.angle
def sample : Sample Y :=
  let b := √(R.B Y)
  let l := R.v/b
  let r := R.B Y/(1+R.u*R.u)
  ⟨R.x Y,R.B Y,R.u/b,l,√(l*l-1/Y.C),r,r*(1/2)-Raw.q Y,
    (Raw.R2 Y-r)/(2*Raw.a Y)⟩
def point : Node := (R.sample Y).node
def start : LocalParam := ⟨0,Y.b*Y.beta,Y.b*Y.l⟩

structure Legal : Prop where
  u_pos : 0<R.u
  v_pos : 0<R.v
  den : 0<R.angle
  height : 0<R.B Y
  rad : 0<(R.sample Y).l*(R.sample Y).l-1/Y.C
  room : R.x Y<1
  bound : R.x Y<R.B Y
  side : 0<R.B Y-R.x Y*R.x Y
end LocalParam

end PL01.Family.TwoQuery.Slate.Motion
