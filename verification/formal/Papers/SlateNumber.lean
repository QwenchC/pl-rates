import Papers.SlateSeed
import Papers.SlateWiden
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}

lemma horner_single (hk : k< n) (x : ℕ) (z : ℂ) :
    horner n (single k x) z=(x:ℂ)*z^k := by
  rw [horner,sum_eq_single_of_mem k (mem_range.mpr hk)]
  · simp [single]
  intro i hi he
  simp [single,he]
@[simp] lemma horner_zero (k : ℕ) (z : ℂ) : horner k (fun _ => 0) z=0 := by simp [horner]
@[simp] lemma rows_zero (d n : ℕ) (z : ℂ) (U : ℕ → ℂ) :
    rows d n (fun _ => 0) z U=0 := by simp [rows,horner,row]

namespace Grid.Small
variable (S : A.Small)
include S
lemma len : 0<2*A.d := Nat.mul_pos two_pos S.deg
lemma constant (he : ‖(A.unit:ℂ)*f-u‖≤e) : Correct A z U (A.constant u e) f := by
  intro h
  have h₀ := Grid.hold_pulse S.single (show 0<A.cols 1 by rw [Grid.cols,one_mul];exact S.len)
    (by rw [Nat.zero_mod];exact S.deg) (show u<radix 192 from of_decide_eq_true h)
  refine ⟨_,_,⟨h₀,Grid.zero S.length⟩,?_⟩
  rw [model,horner_single S.len,rows_zero,add_zero,pow_zero,mul_one]
  exact he
lemma nat (u : ℕ) : Correct A z U (A.nat u) (u:ℂ) := by
  apply S.constant
  simp
lemma rat (u v : ℕ) : Correct A z U (A.rat u v) ((u:ℂ)/v) := by
  apply S.constant
  by_cases hv : v=0
  · simp [hv]
  have hp : 0<v := Nat.pos_of_ne_zero hv
  have e : (A.unit:ℂ)*((u:ℂ)/v)-((A.unit*u/v:ℕ):ℂ)=((A.unit*u%v:ℕ):ℂ)/v := by
    rw [← mul_div_assoc,← Nat.cast_mul,div_sub' (by exact_mod_cast hv : (v:ℂ)≠0)]
    congr 1
    have h : A.unit*u=(A.unit*u%v)+v*(A.unit*u/v) := (Nat.mod_add_div ..).symm
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast h)
  rw [e,norm_div,Complex.norm_natCast,Complex.norm_natCast,Nat.cast_one]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast (Nat.mod_lt (A.unit*u) hp).le)
lemma clock (U : ℕ → ℂ) (z : ℂ) : Correct A z U A.clock z := by
  intro h
  obtain ⟨hk,hu⟩ := of_decide_eq_true (show decide (1<A.d ∧ A.unit<radix 192)=true from h)
  have hj : 1<2*A.d := by omega
  have hc := Grid.hold_pulse S.single (show 1<A.cols 1 by rw [Grid.cols,one_mul];exact hj)
    (by rw [Nat.mod_eq_of_lt hj];exact hk) hu
  refine ⟨_,_,⟨hc,Grid.zero S.length⟩,?_⟩
  rw [model,horner_single hj,rows_zero,add_zero,pow_one,sub_self,norm_zero];positivity
end Grid.Small

end PL01.Family.TwoQuery.Slate
