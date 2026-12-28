import Papers.QuartzPhysical
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion.High
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
variable {Y : Upper.Data} {r : Bool} {a b t u v : ℝ}

def point (Y : Upper.Data) (r : Bool) (b t : ℝ) : Node :=
  ⟨Y.e*Y.e*loc Y r t,(Y.e*Y.B)^2,Y.K,Y.e*b⟩
def path (Y : Upper.Data) (r : Bool) (t : ℝ) := point Y r (oldT Y) t
def shift (Y : Upper.Data) (r : Bool) :=
  if r then -(19/100) else Y.B*Y.B-Y.e*Y.X
def lift (Y : Upper.Data) (r : Bool) (a t : ℝ) := Y.e^2*mass Y r a t
def act (Y : Upper.Data) (r : Bool) (t : ℝ) := (path Y r t).paid Y.row
lemma dist_eq (Y : Upper.Data) (r : Bool) (t : ℝ) : dist Y r t=shift Y r*t := by
  cases r <;> simp [dist,shift]
lemma loc_zero (Y : Upper.Data) (r : Bool) : loc Y r 0=Y.e*Y.X := by simp [loc,dist_eq]
lemma mass_zero (Y : Upper.Data) (r : Bool) (a : ℝ) : mass Y r a 0=Y.V := by simp [mass,dist_eq]
lemma fixed_zero (Y : Upper.Data) (r : Bool) (a : ℝ) : fixed Y r a 0=start Y := by
  rw [fixed,swing,loc_zero,mass_zero];rfl
lemma lift_zero (Y : Upper.Data) (r : Bool) (a : ℝ) : lift Y r a 0=Y.row.s := by
  rw [lift,mass_zero];rfl
lemma start_node (Y : Upper.Data) : (start Y).node=origin Y.row := by
  rw [start,oldT_eq];rfl
lemma path_zero (Y : Upper.Data) (r : Bool) : path Y r 0=origin Y.row := by
  rw [path,point,loc_zero,oldT_eq];rfl

namespace Reference
variable (H : Y.Good)
include H
lemma start_good : (start Y).Good :=
  ⟨H.pos,H.p,H.B,H.Z,H.U,H.K,H.V,
    Real.sqrt_pos.mp H.o,sub_pos.mpr (H.xB.trans H.unit)⟩
lemma not_zero : Y.row.g≠0 :=
  (mul_pos (sq_pos_of_pos H.pos) (div_pos H.y H.k)).ne'
lemma before (r : Bool) (t : ℝ) : (path Y r t).before Y.row := by
  rw [path,point,oldT_eq]
  have hp := Seed.before H.root
  exact hp
lemma origin_fee : (start Y).energy=0 := by
  have h := (start_good H).actual.symm
  rw [h]
  change (start Y).node.margin Y.row Y.row.s=0
  rw [start_node,Node.margin,Seed.free H.root,Seed.k H.root,Seed.x,Seed.start H.root,sub_self]
lemma transfer (G : (swing Y r a b t).Good) (S : (swing Y r a b t).Small)
    (S₀ : (start Y).Small) :
    (point Y r b t).margin Y.row (lift Y r a t)=
      Y.e^4*((swing Y r a b t).merit-(start Y).merit) := by
  have he := (start_good H).energy_eq S₀
  rw [origin_fee H] at he
  change (swing Y r a b t).node.margin (swing Y r a b t).row (swing Y r a b t).row.s=_
  rw [G.actual,G.energy_eq S]
  change (start Y).common+Y.e^4*(swing Y r a b t).merit=_
  change 0=(start Y).common+Y.e^4*(start Y).merit at he
  linarith

lemma loss (G : (fixed Y r a t).Good) (S : (fixed Y r a t).Series) :
    (path Y r t).balance Y.row (lift Y r a t)=Y.e^5*Y.Z*value Y r a t :=
  G.loss S (q:=Y.row.q) (before H r t).symm
end Reference

end PL01.Family.TwoQuery.Slate.Motion.High
