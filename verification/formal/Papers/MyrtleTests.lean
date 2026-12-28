import Papers.MyrtleWay
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {M : Way} {c a t s : ℝ} {b : Bool}
namespace Way

def top (Y : Alpha.Data) (R : LocalParam) (post : Prop) :=
  0<R.u ∧ 0<R.v ∧ 0<R.angle ∧ 0<R.B Y ∧
  0<(R.sample Y).l*(R.sample Y).l-1/Y.C ∧ post
def regularTest (Y : Alpha.Data) (R : LocalParam) (q : ℝ) (post : Prop) :=
  let P := R.sample Y
  0<1-P.x ∧ 0<P.B-P.x ∧ 0<P.B-P.x*P.x ∧ 0<1/Y.z-q ∧
    0<P.near ∧ 0<P.turn q ∧ post
def feeTest (P : Sample Y) (q : ℝ) :=
  (P.cap q<0 ∨ 0<P.balance q) ∧
  (0<P.cap q ∨ 0<P.rest ∨ (0<1/Y.z-P.lower ∧ 0<P.extra))

def gammaTest (Y : Alpha.Data) (M : Way) (a t : ℝ) :=
  let F := M.row Y
  let q := M.lift Y a
  let P := F t
  top Y (M.step Y t) (regularTest Y (M.step Y t) (q t)
    (((P.cap (q t)<0 ∧ Plane.Rise (fun v => (F v).free) t) ∨
      0<P.merit (q t) ∨ (0<P.lifted (q t) ∧ Plane.Rise (fun v => (F v).compare (q v)) t)) ∧
     feeTest P (q t)))

def priority (M : Way) (R : LocalParam) (p : Prop) :=
  match M.bend with
    | some _ => p
    | none => 0<R.v-R.u ∧ p

def meritTest (Y : Alpha.Data) (M : Way) (a t : ℝ) :=
  let P := M.row Y t
  Plane.Rise (fun v => (M.row Y v).merit (M.lift Y a v)) t ∨
    (P.cap (M.lift Y a t)<0 ∧ 0<P.free)
def betaTest (Y : Alpha.Data) (M : Way) (a t : ℝ) :=
  let R := M.step Y t
  let q := M.lift Y a t
  top Y R (priority M R (regularTest Y R q (meritTest Y M a t ∧ feeTest (M.row Y t) q)))
def reduction (b : Bool) : ℝ := if b then 4/125 else 3/200
def transition (Y : Alpha.Data) (M : Way) (a : ℝ) (p : Prop) :=
  match M.tap,M.coeff with
    | some u,some _ => 0<Y.B-Y.x-u ∧ 0<a*u-reduction M.fixed-Y.s ∧ p
    | _,_ => p
def varyTest (Y : Alpha.Data) (M : Way) (a t : ℝ) :=
  let R := M.step Y t
  top Y R (0<R.v-R.u ∧ transition Y M a
    (regularTest Y R (M.lift Y a t)
      (0<(M.row Y t).k-Raw.alpha Y ∧ meritTest Y M a t ∧ Plane.Rise (M.bill Y a) t)))

def gamma (Y : Alpha.Data) (c : ℝ) := ∃ a,0≤a ∧ ∀ t∈Icc (0:ℝ) 1,gammaTest Y (early c) a t
def beta (Y : Alpha.Data) (M : Way) := ∃ a,0≤a ∧ ∀ t∈Icc (0:ℝ) 1,betaTest Y M a t
def vary (Y : Alpha.Data) (M : Way) :=
  ∃ a,Chosen (M.bill Y) a ∧ ∀ t∈Icc (0:ℝ) 1,varyTest Y M a t
end Way

end PL01.Family.TwoQuery.Slate.Motion
