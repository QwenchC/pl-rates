import Papers.LoomBump
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

def stick (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) :=
  earn B*(A.t/Saddle.total A.first)*δ

def ahead (A : Jet (Ix N)) (p : Ix N) := ∑ i : Ix N, if p< i then theta A i else 0
def behind (A : Jet (Ix N)) (p : Ix N) := ∑ i : Ix N, if i<p then theta A i else 0
def links (M : Mat N) (A : Jet (Ix N)) (p q : Ix N) :=
  ∑ i : Ix N, if i<p then theta A i*M i q else 0

lemma early_impact (hp : p.val≤k) (A : Jet (Ix N)) (M : Mat N) (q : Ix N) :
    dotV (theta A) (impact k M p q)=links M A p q-behind A p*M p q := by
  rw [dotV,links,behind,sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [impact,hit,hit,ite_eq_left hp]
  by_cases h : i<p
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_right (not_le.mpr (show i.val<p.val from h))]
    ring
  rw [ite_eq_right h,ite_eq_right h,ite_eq_left (show p.val≤ i.val from le_of_not_gt h)]
  ring

lemma late_impact (hp : k<p.val) (A : Jet (Ix N)) (M : Mat N) (q : Ix N)
    (hm : ∀ j,p<j → M j q=0) :
    dotV (theta A) (impact k M p q)=ahead A p*M p q := by
  rw [dotV,ahead,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [impact,hit,hit,ite_eq_right hp.not_ge]
  rcases lt_trichotomy p i with h|e|h
  · rw [hm i h,ite_eq_left h,ite_eq_left (show p.val≤ i.val from h.le)]
    ring
  · subst i
    simp
  rw [ite_eq_right (not_lt.mpr h.le),ite_eq_right (show ¬p.val≤ i.val from not_le.mpr h)]
  ring

namespace Point
variable (K : Point k δ B A)
include K

lemma sticks : 0< stick δ B A := mul_pos
  (mul_pos K.earn_pos (div_pos K.price.tp K.price.dp)) K.price.pos

lemma equation (hk : k≤N) (h : q<p) :
    matrix B p q=earn B*δ^2*hit p k*matrix B p q+
      stick δ B A*dotV (theta A) (impact k (matrix B) p q) := by
  have e := K.station h
  rw [taxD_eq h hk] at e
  rw [stick,earn]
  linear_combination e

lemma early (hk : k≤N) (h : q<p) (hp : p.val≤k) :
    (1-earn B*δ^2+stick δ B A*behind A p)*matrix B p q=
       stick δ B A*links (matrix B) A p q := by
  have e := K.equation hk h
  rw [early_impact hp,hit,ite_eq_left hp] at e
  linear_combination e

lemma later (ht : tight δ B A) (hp : k<p.val) (h : q<p) : matrix B p q=0 := by
  suffices ∀ n : ℕ,∀ p : Ix N,N-p.val=n → k<p.val → q<p → matrix B p q=0 from this _ p rfl hp h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p ep hp h
    have he (j) (hj : p<j) : matrix B j q=0 := by
      have hu : p.val<j.val := hj
      exact ih (N-j.val) (by omega) j rfl (hp.trans hu) (h.trans hj)
    have h₁ : ahead A p≤Saddle.total (theta A) := by
      refine sum_le_sum fun i _ => ?_
      split
      · exact le_rfl
      exact (K.theta_pos i).le
    have h₂ : stick δ B A*ahead A p<1 := by
      unfold tight allowance at ht
      have h₃ := mul_le_mul_of_nonneg_left h₁ K.sticks.le
      unfold stick at *
      linarith only [ht,h₃,mul_nonneg K.earn_pos.le (sq_nonneg δ)]
    have e := K.equation (by omega) h
    rw [late_impact hp A _ q he,hit,ite_eq_right hp.not_ge] at e
    apply (mul_eq_zero.mp (show (1-stick δ B A*ahead A p)*matrix B p q=0 by
      linear_combination e)).resolve_left
    exact (sub_pos.mpr h₂).ne'
end Point

end PL01.Family.Coin.Fixed.Core.Star
