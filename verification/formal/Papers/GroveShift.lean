import Papers.GroveCenter
import Papers.GroveSchwarz
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g : ℂ}
set_option maxRecDepth 4000

def dropVal (A : Grid) (k : ℕ) (F : ℕ → ℤ) (z x : ℂ) :=
  ∑ i∈range (size A-k),(F (k+i):ℂ)*power A z x i
def dropMag (A : Grid) (k w : ℕ) :=
  spread 512 192 (size A-k) (w/(radix 512)^k)
lemma shift_digits {w : ℕ} (H : Signed 512 192 n w F) (hk : k≤ n) :
    Signed 512 192 (n-k) (w/(radix 512)^k) (fun i => F (k+i)) := by
  have h1 : w/radix 512^k<radix 512^(n-k) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (radix_pos _) _),← pow_add,Nat.sub_add_cancel hk]
    exact H.digs.lt
  have h2 (i : ℕ) : lane 512 (w/radix 512^k) i=lane 512 w (k+i) := by
    rw [lane,lane,Nat.div_div_eq_div_mul,pow_add]
  have h : Digits 512 (n-k) (w/radix 512^k) (bump 192 (fun i => F (k+i))) := by
    apply digits_of_get h1
    intro i hi
    rw [h2,H.digs.get (show k+i< n by omega)]
    rfl
  refine ⟨by decide,?_,fun i hi => H.limits _ (by omega)⟩
  rw [h.val,bump_eval (by decide : 192<512) (fun i hi => (H.limits _ (by omega : k+i< n)).1)]
lemma Field.drop {w : ℕ} (H : Field A w F) (S : Room A) (hk : k≤ size A) :
    dropMag A k w=taxi (size A-k) (fun i => F (k+i)) :=
  (shift_digits H.toSigned hk).spread_eq (Grid.limit_lo ((Nat.sub_le ..).trans S.length))
lemma drop_0 (A : Grid) (F : ℕ → ℤ) (z x : ℂ) : dropVal A 0 F z x=value A F z x := by
  simp [dropVal,value]
lemma drop_eq (S : Room A) (hk : k+2*A.d≤ size A) (F : ℕ → ℤ) (z x : ℂ) :
    dropVal A k F z x=dropVal A k F z 0+x*dropVal A (k+2*A.d) F z x := by
  have hp := Nat.mul_pos two_pos S.d
  have he (x : ℂ) : dropVal A k F z x=
      horner (2*A.d) (fun i => F (k+i)) z+x*dropVal A (k+2*A.d) F z x := by
    have h : size A-k=2*A.d+(size A-(k+2*A.d)) := by omega
    rw [dropVal,h,sum_range_add,dropVal,mul_sum]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have h' := mem_range.mp hi
      rw [power,Nat.mod_eq_of_lt h',Nat.div_eq_of_lt h',pow_zero,mul_one]
    apply sum_congr rfl
    intro i hi
    simp only [power,← Nat.add_assoc k (2*A.d) i,Nat.add_mod_left,
      Nat.add_div_left _ hp,pow_succ]
    ring
  rw [he x,he 0,zero_mul,add_zero]

lemma diff_drop (A : Grid) (k : ℕ) (F : ℕ → ℤ) (z : ℂ) (x : ℂ) :
    DifferentiableAt ℂ (dropVal A k F z) x := by
  unfold dropVal power
  fun_prop

end PL01.Family.TwoQuery.Slate.Plane
