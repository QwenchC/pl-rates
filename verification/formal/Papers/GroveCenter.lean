import Papers.GroveArithmetic
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}

def coeffInt (X : Box) (i : ℕ) := (lane 512 X.word i:ℤ)-radix 192
def drift (A : Grid) (X : Box) := total A X-(coeffInt X 0).natAbs
def lower (A : Grid) (X : Box) := (coeffInt X 0).natAbs-drift A X
def positive (A : Grid) (X : Box) := (coeffInt X 0).toNat-drift A X
def negative (A : Grid) (X : Box) := (-(coeffInt X 0)).toNat-drift A X

lemma Room.len (S : Room A) : 0< size A := by
  have hn := S.n
  have hd := S.d
  unfold size lim Grid.cols;positivity

lemma tail_sum {k : ℕ} (hz : ‖z‖≤1) (hx : ‖x‖≤1)
    (e : size A=k+1) (F : ℕ → ℤ) :
    ‖value A F z x-F 0‖+((F 0).natAbs:ℝ)≤(taxi (size A) F:ℝ) := by
  have hp : power A z x 0=1 := by simp [power]
  rw [value,taxi,e,sum_range_succ',sum_range_succ',hp,mul_one,
    add_sub_cancel_right,Nat.cast_add]
  apply add_le_add_left
  rw [Nat.cast_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i hi
  rw [norm_mul,Complex.norm_intCast,abs_nat_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (power_norm hz hx _ _)

namespace Fits
variable (H : Fits A z x X f) (S : Context A z x)
include H S
lemma around : ‖(A.unit:ℂ)*f-coeffInt X 0‖≤drift A X := by
  obtain ⟨F,hf,he⟩ := H
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero S.len.ne'
  have ht := tail_sum S.p S.q hk F
  have h : coeffInt X 0=F 0 := hf.get S.len
  have hv : metric A X=taxi (size A) F := hf.spread_eq (Grid.limit_lo S.length)
  rw [drift,h,total,hv,Nat.cast_sub ((taxi_bound S.len F).trans (Nat.le_add_right ..)),Nat.cast_add]
  have hs := dist_triangle ((A.unit:ℂ)*f) (value A F z x) (F 0)
  simp only [dist_eq_norm_sub] at hs
  linarith

lemma abs_lower : (lower A X:ℝ)≤A.unit*‖f‖ := by
  rw [lower]
  rcases le_total (coeffInt X 0).natAbs (drift A X) with hp|hp
  · rw [Nat.sub_eq_zero_of_le hp,Nat.cast_zero];positivity
  rw [Nat.cast_sub hp,abs_nat_abs]
  have hb := norm_sub_norm_le ((coeffInt X 0):ℂ) (A.unit*f)
  rw [Complex.norm_intCast,norm_mul,Complex.norm_natCast,norm_sub_rev] at hb
  linarith [H.around S]
lemma ne_zero (hh : 0<lower A X) : f≠0 := by
  have hv := (show (0:ℝ)<lower A X by exact_mod_cast hh).trans_le (H.abs_lower S)
  intro h0
  simp [h0] at hv
lemma real_bounds :
    |(A.unit:ℝ)*f.re-(coeffInt X 0:ℝ)|≤drift A X := by
  simpa only [Complex.sub_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,Complex.intCast_re] using
    (Complex.abs_re_le_norm _).trans (H.around S)
lemma pos (hh : 0<positive A X) : (positive A X:ℝ)≤A.unit*f.re := by
  have he := H.real_bounds S
  rw [positive] at hh ⊢
  rw [Nat.cast_sub (by omega),← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  linarith [abs_le.mp he]
lemma pos_re (hh : 0<positive A X) : 0<f.re :=
  pos_of_mul_pos_right ((show (0:ℝ)<positive A X by exact_mod_cast hh).trans_le
    (H.pos S hh)) A.up_real.le
lemma neg_re (hh : 0< negative A X) : f.re<0 := by
  have he := H.real_bounds S
  rw [negative] at hh
  have ht : (drift A X:ℝ)< -(coeffInt X 0:ℝ) := by
    rw [← Int.cast_neg]
    exact_mod_cast (show (drift A X:ℤ)< -(coeffInt X 0) by omega)
  exact neg_of_mul_neg_right (by linarith [abs_le.mp he] : (A.unit:ℝ)*f.re<0) A.up_real.le
end Fits

end PL01.Family.TwoQuery.Slate.Plane
