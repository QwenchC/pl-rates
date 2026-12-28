import Papers.SlateCenter
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
variable {X Y Z : Jet}

set_option maxRecDepth 4000
lemma abs_nat_abs (i : ℤ) : ((i.natAbs:ℕ):ℝ)=|(i:ℝ)| := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

lemma plus_minus_sub {m n : ℕ} {v : ℤ} (he : (m:ℤ)-n=v) :
    ((m-n:ℕ):ℝ)-((n-m:ℕ):ℝ)=v := by
  have hh : ((m-n:ℕ):ℤ)-((n-m:ℕ):ℤ)=v := by omega
  exact_mod_cast hh

namespace Encloses
variable (H : Encloses A z U X f) (S : A.Small) (h : Domain A z U)
include H S h
lemma lower : (A.lower X:ℝ)≤A.unit*‖f‖ := by
  obtain ⟨F,G,hv,he⟩ := H
  have hr := hv.around S h he
  rw [Grid.lower]
  rcases le_total (A.abs0 X) (A.radius X) with hp|hp
  · rw [Nat.sub_eq_zero_of_le hp,Nat.cast_zero];positivity
  rw [Nat.cast_sub hp,hv.pivot_abs S,abs_nat_abs]
  have hb := norm_sub_norm_le ((F 0):ℂ) (A.unit*f)
  rw [Complex.norm_intCast,norm_mul,Complex.norm_natCast,norm_sub_rev] at hb
  linarith
lemma ne_zero (hh : 0<A.lower X) : f≠0 := by
  have hv := (show (0:ℝ)<A.lower X by exact_mod_cast hh).trans_le (H.lower S h)
  intro h0
  simp [h0] at hv
lemma real_bounds : (A.plus0 X:ℝ)-A.neg0 X-A.radius X≤A.unit*f.re ∧
    A.unit*f.re≤(A.plus0 X:ℝ)-A.neg0 X+A.radius X := by
  obtain ⟨F,G,hv,he⟩ := H
  have hr := (Complex.abs_re_le_norm _).trans (hv.around S h he)
  have hq : (A.plus0 X:ℝ)-A.neg0 X=(F 0:ℝ) := plus_minus_sub (hv.pivot S)
  simp only [Complex.sub_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
    sub_zero,Complex.intCast_re] at hr
  rw [hq]
  constructor <;> linarith [abs_le.mp hr]
lemma pos (hh : 0<A.positive X) : (A.positive X:ℝ)≤A.unit*f.re := by
  have he := H.real_bounds S h
  rw [Grid.positive] at hh ⊢
  have hb : A.neg0 X=0 := by unfold Grid.plus0 at hh;unfold Grid.neg0;omega
  rw [hb,Nat.cast_zero,sub_zero] at he
  rw [Nat.cast_sub (by omega)]
  exact he.1
lemma pos_re (hh : 0<A.positive X) : 0<f.re :=
  pos_of_mul_pos_right ((show (0:ℝ)<A.positive X by exact_mod_cast hh).trans_le
    (H.pos S h hh)) A.up_real.le
lemma neg_re (hh : 0<A.negative X) : f.re<0 := by
  have he := H.real_bounds S h
  rw [Grid.negative] at hh
  have hb : A.plus0 X=0 := by unfold Grid.neg0 at hh;unfold Grid.plus0;omega
  have ht : (A.radius X:ℝ)<A.neg0 X := by exact_mod_cast Nat.lt_of_sub_pos hh
  rw [hb,Nat.cast_zero] at he
  exact neg_of_mul_neg_right (by linarith : (A.unit:ℝ)*f.re<0) A.up_real.le
end Encloses

end PL01.Family.TwoQuery.Slate
