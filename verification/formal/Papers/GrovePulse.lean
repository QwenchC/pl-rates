import Papers.GroveCenter
import Papers.SlateNumber
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g α β : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}

def pulse (A : Grid) (k u : ℕ) := center 512 192 (size A)+u*radix 512^k
def constant (A : Grid) (u e : ℕ) : Box := ⟨pulse A 0 u,e,decide (u<radix 192)⟩
def nat (A : Grid) (u : ℕ) := constant A (A.unit*u) 0
def rat (A : Grid) (u v : ℕ) := constant A (A.unit*u/v) 1
lemma hold_pulse {u k : ℕ} (hk : k< size A) (hd : mask A k≠0) (hu : u<radix 192) :
    Field A (pulse A k u) (single k u) := by
  refine ⟨⟨by decide,?_,?_⟩,?_⟩
  · rw [pulse,center,single_encode hk]
    push_cast;ring
  · intro i hi;unfold single;split <;> omega
  intro i hi he
  exact ite_eq_right (show i≠k by intro h;rw [h] at he;exact hd he)
lemma single_value (A : Grid) (u k : ℕ) (z x : ℂ) (hk : k< size A) :
    value A (single k u) z x=(u:ℂ)*power A z x k := by
  rw [value,sum_eq_single_of_mem k (mem_range.mpr hk)]
  · simp [single]
  intro i hi he
  simp [single,he]

namespace Room
variable (S : Room A)
include S
lemma fixed {u e : ℕ} (he : ‖(A.unit:ℂ)*f-u‖≤e) : Safe A z x (constant A u e) f := by
  intro h
  have hl : 0<lim A := by have := S.len;unfold size at *;omega
  have hm : mask A 0≠0 := by simp [mask,hl,below,S.d]
  refine ⟨_,hold_pulse S.len hm (show u<radix 192 from of_decide_eq_true h),?_⟩
  rw [single_value _ _ _ _ _ S.len]
  simpa only [power,Nat.zero_mod,Nat.zero_div,pow_zero,mul_one,constant] using he
lemma nat (u : ℕ) : Safe A z x (Plane.nat A u) (u:ℂ) := by
  apply S.fixed
  simp
lemma rat (u v : ℕ) : Safe A z x (Plane.rat A u v) ((u:ℂ)/v) := by
  apply S.fixed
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
end Room

end PL01.Family.TwoQuery.Slate.Plane
