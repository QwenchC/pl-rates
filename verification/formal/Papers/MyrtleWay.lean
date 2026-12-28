import Papers.MyrtleActive
import Papers.MyrtleInactive
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}

/-- The first three cases use the curved interpolation. The other cases
have zero or linear displacement of the two direction variables. -/
structure Way where
  tap : Option ℝ
  fixed : Bool
  bend : Option ℝ
  coeff : Option ℝ
namespace Way
def early (c : ℝ) : Way := ⟨none,false,some c,none⟩
def plain : Way := ⟨none,false,none,none⟩
def reachStep (b : Bool) : ℝ := if b then 2/25 else 1/10
def coeffStep (b : Bool) : ℝ := if b then 5 else 3/2
def direct (b : Bool) : Way := ⟨none,b,none,some (coeffStep b)⟩
def shoulder (b : Bool) : Way := ⟨some (reachStep b),b,none,some (coeffStep b)⟩
variable (M : Way) (Y : Alpha.Data)
def dist (t : ℝ) := match M.tap with
  | none => Y.x*t
  | some c => 0-c*t
def shift := match M.tap with
  | none => Y.x
  | some c => -c
def jump (t : ℝ) :=
  if M.fixed then 0 else match M.tap with
    | none => M.dist Y t
    | some _ => M.dist Y t*(1-t)
def target (c : ℝ) := √((Y.S+Raw.loss Y/Raw.a Y-c)/(2*Raw.q Y)-1)
def step (t : ℝ) : LocalParam :=
  let u₀ := Y.b*Y.beta
  let v₀ := Y.b*Y.l
  let d := M.dist Y t
  match M.bend with
  | some c =>
    let m := Y.x*(5/8)
    let u := u₀+t*(m+t*(target Y c-u₀-m))
    ⟨d,u,u+(v₀-u₀)*(1-t)⟩
  | none => ⟨d,u₀+(9/10)*M.jump Y t,v₀+(2/5)*M.jump Y t⟩
def lift (a t : ℝ) :=
  let d := M.dist Y t
  match M.bend with
  | some _ => a*d*(1+(3/5)*(1-t))
  | none => match M.coeff with
    | some c => Y.s+a*d+c*(d*d)
    | none => Y.s+a*d
def row (t : ℝ) := (M.step Y t).sample Y
def path (t : ℝ) := (M.step Y t).point Y
def bill (a t : ℝ) := (M.row Y t).balance (M.lift Y a t)
def act (t : ℝ) := (M.path Y t).d (Y.row false)
lemma dist_eq (t : ℝ) : M.dist Y t=M.shift Y*t := by
  unfold dist shift
  split <;> ring
lemma anchor : M.step Y 0=LocalParam.start Y := by
  have hu : M.dist Y 0=0 := by rw [dist_eq,mul_zero]
  have hv : M.jump Y 0=0 := by
    unfold jump;split; rfl
    split <;> simp [hu]
  simp only [step,hu,LocalParam.start]
  split <;> simp [hv]
end Way

end PL01.Family.TwoQuery.Slate.Motion
