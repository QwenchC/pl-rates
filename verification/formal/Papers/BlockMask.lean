import Mathlib
/-! A no-borrow test for simultaneous inequalities on blocks of binary digits. -/
namespace PL01.Family.BoxProof

def base (k : ℕ) := 2^(k+1)
def digit (k x i : ℕ) := x/(base k)^i % base k
def mask (k n : ℕ) := ((base k)^n-1)/(base k-1)*2^k
variable {k n i x y m a b c : ℕ}

lemma base_eq (k : ℕ) : base k=2^k*2 := pow_succ _ _
lemma base_big (k : ℕ) : 1 < base k := by rw [base_eq]; have : 0<2^k := pow_pos (by decide) k; omega
lemma base_pos (k : ℕ) : 0 < base k := Nat.zero_lt_of_lt (base_big k)

lemma mask_succ (k n : ℕ) : mask k (n+1) = 2^k+base k*mask k n := by
  have hb := base_big k
  have ht := Nat.one_le_pow n (base k) (base_pos k)
  have h : ((base k)^(n+1)-1) = (base k-1)*(1+base k*((base k^n-1)/(base k-1))) := by
    have hq : (base k-1) ∣ base k^n-1 := Nat.sub_dvd_pow_sub_pow _ 1 n |>.trans (by simp)
    rw [mul_add,mul_one,mul_left_comm _ (base k),Nat.mul_div_cancel' hq,pow_succ,
      Nat.mul_sub,mul_one]
    rw [mul_comm (base k ^ n)]
    have := Nat.le_mul_of_pos_right (base k) ht
    omega
  rw [mask,mask,h,Nat.mul_div_cancel_left _ (by omega),add_mul,one_mul,mul_assoc]

lemma mask_div (h : i≤n) : mask k n/base k^i=mask k (n-i) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hlt : 2^k<base k := by rw [base_eq]; have : 0<2^k := pow_pos (by decide) k; omega
      rw [mask_succ,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (base_pos k),
        Nat.div_eq_of_lt hlt,zero_add,ih (by omega)]
      simp

lemma mask_digit (h : i<n) : digit k (mask k n) i=2^k := by
  have hlt : 2^k<base k := by rw [base_eq]; have : 0<2^k := pow_pos (by decide) k; omega
  rw [digit,mask_div h.le,show n-i=n-i-1+1 by omega,mask_succ,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hlt]

lemma digit_bit (k x i : ℕ) :
    (digit k x i).testBit k=x.testBit (k+(k+1)*i) := by
  rw [digit,base,← pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp

lemma checked_bit (h : i<n) (hu : x &&& mask k n=0) : digit k x i<2^k := by
  have h1 := digit_bit k (mask k n) i
  rw [mask_digit h,Nat.testBit_two_pow,decide_eq_true_eq.mpr rfl] at h1
  have h2 := digit_bit k (x &&& mask k n) i
  rw [Nat.testBit_and,← h1,Bool.and_true,← digit_bit,hu,show digit k 0 i=0 by simp [digit]] at h2
  by_contra! hh
  have h3 : digit k x i < 2^k*2 := by
    rw [← base_eq];exact Nat.mod_lt _ (base_pos k)
  have h4 : digit k x i / 2^k=1 := Nat.div_eq_of_lt_le (by simpa) (by simpa [mul_comm] using h3)
  simp [Nat.testBit_eq_decide_div_mod_eq,h4] at h2

end PL01.Family.BoxProof
