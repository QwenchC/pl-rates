import Papers.CoveAxis
import Papers.LoomSafety
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

def timeCap (R : Device N k) (x : Laboratory N) := Saddle.speed x.2.1+x.1*cap R x

lemma time_cap (R : Device N k) (x : Laboratory N) (h : Usable R x.1 x.2) :
    height R x=timeCap R x^2/2 := by
  have e := h.1.arc.choose_spec.time
  exact congrArg (fun t : ℝ => t^2/2) e

lemma time_cont (R : Device N k) (hn : 2≤N) :
    ContinuousAt (timeCap R) (atZero N k) := by
  have hp : 0<N := by omega
  have h : ContinuousAt (fun x : Laboratory N => Saddle.speed x.2.1) (atZero N k) :=
    (speed_cda (x₀:=atZero N k) (Q:=fun x => x.2.1) (by fun_prop) (regular_diag (share_pos hp) _)
      (diag_mass (share_pos hp))).continuousAt
  exact h.add (continuousAt_fst.mul (cap_strict hn R).cont)

lemma time_origin (R : Device N k) (hn : 2≤N) :
    timeCap R (atZero N k)=√2 := by
  change Saddle.speed (seed N)+0*_=_
  rw [seed_time (by omega),zero_mul,add_zero]

def surplus (K : Couple N k) (S : Device N i) (p : Ix N) (η : ℝ) (x : RunSpace N) :=
  let u := data K.toGerm i p η x
  let v := data K.toGerm k p η x
  (cap S u-cap K.test v)*(timeCap S u+timeCap K.test v)/2-
    x.1.1*(debitAt k (table (K.block x.1.1)) (matrix (K.block x.1.1))-
      debitAt i (table (K.block x.1.1)) (matrix (K.block x.1.1)))

lemma surplus_eq (K : Couple N k) (S : Device N i) (p : Ix N) (η : ℝ) (x : RunSpace N)
    (hu : Usable S x.1.1 (data K.toGerm i p η x).2)
    (hv : Usable K.test x.1.1 (data K.toGerm k p η x).2) :
    height S (data K.toGerm i p η x)-energyAt K.toGerm i x.1.1 =
      height K.test (data K.toGerm k p η x)-energyAt K.toGerm k x.1.1+
      x.1.1*surplus K S p η x := by
  rw [time_cap _ _ hu,time_cap _ _ hv]
  have e : timeCap S (data K.toGerm i p η x)-timeCap K.test (data K.toGerm k p η x)=
      x.1.1*(cap S (data K.toGerm i p η x)-cap K.test (data K.toGerm k p η x)) := by
    unfold timeCap
    have hm : (data K.toGerm i p η x).2.1=(data K.toGerm k p η x).2.1 := rfl
    rw [hm,add_sub_add_left_eq_sub,mul_sub]
    rfl
  unfold surplus energyAt
  dsimp only
  linear_combination (timeCap S (data K.toGerm i p η x)+timeCap K.test (data K.toGerm k p η x))/2*e

end PL01.Family.Coin.Fixed.Core.Star
