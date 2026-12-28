import Papers.TrellisRoot
import Papers.TrellisDivision
import PL01.AtanCheck
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
variable {x y z : ℝ} {i j k l n : ℕ}
namespace Turn
def scale : ℕ := unit
def val (n : ℕ) : ℝ := (n : ℝ) / scale
def twice (n : ℕ) := (2*n*scale^2)/(scale^2-n^2)
lemma scale_pos : (0:ℝ) < scale := up
lemma doubling {n : ℕ} (hn : n < scale) :
    arctan (val (twice n)) ≤ 2*arctan (val n) ∧
      2*arctan (val n) ≤ arctan (val (twice n + 1)) := by
  have hs := scale_pos
  have h : n^2 < scale^2 := Nat.pow_lt_pow_left hn (by decide)
  have hh : (n:ℝ)^2 < (scale:ℝ)^2 := by exact_mod_cast h
  have h1 : val n*val n < 1 := by
    unfold val
    field_simp
    exact hh
  have hm := Nat.sub_pos_of_lt h
  have hm' := sub_pos.mpr hh
  have hd : 0 < 1-val n*val n := sub_pos.mpr h1
  rw [two_mul,arctan_add h1, arctan_strictMono.le_iff_le,arctan_strictMono.le_iff_le]
  have ht : (val n+val n)/(1-val n*val n) = 2*n*scale/((scale:ℝ)^2-(n:ℝ)^2) := by
    unfold val at *
    field_simp
    ring
  rw [ht]
  have lo : (twice n : ℝ)*((scale:ℝ)^2-(n:ℝ)^2) ≤ 2*n*scale^2 := by
    have hh' : (↑(twice n * (scale^2-n^2)) : ℝ) ≤ ↑(2*n*scale^2 : ℕ) :=
      Nat.cast_le.mpr (Nat.div_mul_le_self _ _)
    rw [Nat.cast_mul,Nat.cast_sub h.le] at hh'
    push_cast at hh'
    exact hh'
  have hi : 2*(n:ℝ)*scale^2 < ((twice n:ℝ)+1)*((scale:ℝ)^2-(n:ℝ)^2) := by
    have hh' : (↑(2*n*scale^2 : ℕ) : ℝ) < ↑((scale^2-n^2)*(twice n+1) : ℕ) :=
      Nat.cast_lt.mpr (Nat.lt_mul_div_succ _ hm)
    rw [Nat.cast_mul (scale^2-n^2),Nat.cast_sub h.le,mul_comm (↑(scale^2 : ℕ)-(↑(n^2 : ℕ):ℝ))] at hh'
    push_cast at hh'
    exact hh'
  unfold val
  rw [Nat.cast_add_one,div_le_div_iff₀ hs hm',div_le_div_iff₀ hm' hs]
  constructor <;> linarith only [lo,hi]

def ok (lower : Bool) (t x : ℕ) : ℕ → Bool
  | 0 => if lower then decide (x ≤ t) else decide (t ≤ x)
  | k+1 => decide (x < scale) && ok lower t (twice x + lower.toNat) k

lemma checked {t x k : ℕ} :
    (ok true t x k = true → (2:ℝ)^k * arctan (val x) ≤ arctan (val t)) ∧
    (ok false t x k = true → arctan (val t) ≤ (2:ℝ)^k * arctan (val x)) := by
  induction k generalizing x with
  | zero =>
    simp only [ok, ite_true, Bool.false_eq_true, ite_false, decide_eq_true_eq, pow_zero, one_mul,
      arctan_strictMono.le_iff_le]
    have h : Monotone val := fun i j hij => div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) scale_pos.le
    exact ⟨fun hx => h hx,fun hx => h hx⟩
  | succ k ih =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,
      add_zero,pow_succ,mul_assoc]
    constructor
    · rintro ⟨hx,ht⟩
      exact (mul_le_mul_of_nonneg_left (doubling hx).2 (by positivity)).trans (ih.1 ht)
    · rintro ⟨hx,ht⟩
      exact (ih.2 ht).trans (mul_le_mul_of_nonneg_left (doubling hx).1 (by positivity))

lemma atan_lower {t i : ℕ} {x : ℝ} (h : ok true t i 152 = true) (ht : val t ≤ x) :
    (2:ℝ)^152*(val i - val i^3) ≤ arctan x := by
  have hi : 0 ≤ val i := by unfold val; positivity
  exact (mul_le_mul_of_nonneg_left (PL01.Numeric.small_atan hi).1 (by positivity : (0:ℝ) ≤ 2^152)).trans
    ((checked.1 h).trans (arctan_strictMono.monotone ht))

lemma atan_upper {t i : ℕ} {x : ℝ} (h : ok false t i 152 = true) (ht : x ≤ val t) :
    arctan x ≤ (2:ℝ)^152*val i := by
  have hi : 0 ≤ val i := by unfold val; positivity
  exact ((arctan_strictMono.monotone ht).trans (checked.2 h)).trans
    (mul_le_mul_of_nonneg_left (PL01.Numeric.small_atan hi).2 (by positivity))


structure Angle where
  t : ℕ
  start : ℕ
  stop : ℕ

namespace Angle
variable (a : Angle)
def arg := Cell.lift a.t
def rad := arctan (val a.t)
def safe := decide (0 < a.t) && ok true a.t a.start 152 && ok false a.t a.stop 152
def theta : Cell :=
  let z := Cell.lift a.start
  let lo := Cell.nat (2^152)*(z-z.sq*z)
  let hi := Cell.nat (2^152)*Cell.lift a.stop
  ⟨lo.lo,hi.hi⟩

lemma point (n : ℕ) : (Cell.lift n).Holds (val n) := by
  simpa only [value,Int.cast_natCast,val,scale] using Cell.exactValue n
lemma bounds (h : a.safe=true) : 0 < val a.t ∧ a.theta.Holds a.rad := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at h
  have hp : 0 < val a.t := div_pos (by exact_mod_cast h.1.1) scale_pos
  have h2 : (Cell.nat (2^152)).Holds ((2:ℝ)^152) := by
    rw [← show ((2^152:ℕ):ℝ) = (2:ℝ)^152 by norm_cast]
    exact Cell.natValue _
  have hz := point a.start
  have lo := h2.mul (hz.sub (hz.sq.mul hz))
  have hi := h2.mul (point a.stop)
  rw [←pow_succ] at lo
  exact ⟨hp,lo.1.trans (atan_lower h.1.2 le_rfl),(atan_upper h.2 le_rfl).trans hi.2⟩
end Angle
end Turn

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
