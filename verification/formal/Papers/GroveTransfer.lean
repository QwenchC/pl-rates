import Papers.GroveShrink
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g : ℂ}
set_option maxRecDepth 4000

lemma half_cost (F : ℕ → ℤ) (i d : ℕ) (hz : ‖z‖≤1) :
    ‖(F i:ℂ)*(z/2)^i-(reduced d F i:ℂ)*z^i‖≤budget d F i := by
  have h : ‖z‖^i≤1 := pow_le_one₀ (norm_nonneg _) hz
  have hv : (0:ℝ)<↑(radix i) := by exact_mod_cast radix_pos _
  rw [show (F i:ℂ)*(z/2)^i-(reduced d F i:ℂ)*z^i=
    (((F i:ℂ)-(radix i:ℂ)*reduced d F i)/radix i)*z^i by
      rw [radix,Nat.cast_pow,Nat.cast_ofNat,div_pow]
      field_simp,norm_mul,norm_pow]
  refine (mul_le_of_le_one_right (norm_nonneg _) h).trans ?_
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ hv,
    ← Int.cast_natCast (radix i) (R:=ℂ),← Int.cast_mul,← Int.cast_sub,
    Complex.norm_intCast,← abs_nat_abs]
  unfold budget
  split
  next hi =>
    rw [reduced,ite_eq_left hi,Nat.cast_one,one_mul]
    exact_mod_cast (quant_error i F i).le
  next hi =>
    rw [reduced,ite_eq_right hi,mul_zero,sub_zero]
    exact_mod_cast cast_upper (F i).natAbs (radix i) (radix_pos i)

lemma half_value (S : Room A) (F : ℕ → ℤ) (hd : A.d≤ n) (z x : ℂ) :
    value A (reduced A.d F) z x=horner n (reduced A.d F) z := by
  have h : horner n (reduced A.d F) z=horner A.d (reduced A.d F) z := by
    rw [horner,horner,← prefix_sum hd (fun i => (reduced A.d F i:ℂ)*z^i)]
    apply sum_congr rfl
    intro i hi; split
    · rfl
    next h => simp [reduced,h]
  rw [h,value,horner,← prefix_sum S.first' (fun i => (reduced A.d F i:ℂ)*z^i)]
  apply sum_congr rfl
  intro i hi
  split
  next hh =>
    have h : i<2*A.d := by omega
    rw [power,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,pow_zero,mul_one]
  next hh => simp [reduced,hh]

lemma reduce_error (S : Room A) (hd : A.d≤ n) (F : ℕ → ℤ) (hz : ‖z‖≤1) (x : ℂ) :
    ‖horner n F (z/2)-value A (reduced A.d F) z x‖≤ space A.d F n := by
  rw [half_value S F hd,horner,horner,← sum_sub_distrib,space_eq,Nat.cast_sum]
  exact (norm_sum_le ..).trans (sum_le_sum (fun i _ => half_cost _ _ _ hz))

end PL01.Family.TwoQuery.Slate.Plane
