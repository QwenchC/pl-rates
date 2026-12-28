import Papers.SlateBias
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J : ℕ → ℤ}

def quant (w h k n x : ℕ) :=
  (x>>>k) &&& ((2*radix h-1)*repeatOnes w n)
def quantZ (k : ℕ) (F : ℕ → ℤ) (i : ℕ) := F i/(radix k:ℤ)

lemma digit_shift (hz : x<2*radix (h+k)) :
    ((x>>>k) &&& (2*radix h-1))=x/radix k := by
  rw [Nat.shiftRight_eq_div_pow,show 2*radix h=2^(h+1) by rw [pow_succ',radix],
    Nat.and_two_pow_sub_one_eq_mod]
  rw [radix_add,← mul_assoc] at hz
  apply Nat.mod_eq_of_lt
  rw [pow_succ']
  exact (Nat.div_lt_iff_lt_mul (radix_pos k)).mpr hz

lemma quant_one (hi : -(radix (h+k):ℤ)≤F i) :
    (bump (h+k) F i/radix k:ℕ)=(radix h:ℤ)+quantZ k F i := by
  have hk : (radix k:ℤ)≠0 := Int.ofNat_ne_zero.mpr (radix_pos k).ne'
  rw [quantZ,bump,Int.natCast_ediv,Int.toNat_of_nonneg (by omega),
    radix_add,Nat.cast_mul,add_comm ((radix h:ℤ)*radix k),
    Int.add_mul_ediv_right _ _ hk,add_comm]

lemma quant_ok (D : Signed w (h+k) n x F) :
    Signed w h n (quant w h k n x) (quantZ k F) := by
  have hh := D.wide
  have hl : h<w := by omega
  have h₁ := two_radix hl
  have h₂ : 0<radix h := radix_pos _
  have M := (ones (Nat.zero_lt_of_lt hl) n).times (2*radix h-1)
    (fun _ _ => by rw [mul_one];omega)
  have hf := D.digs.filterBits M (show k+(h+1)≤w by omega)
    (fun _ _ => by rw [mul_one,pow_succ'];unfold radix at *;omega)
  have hg : Digits w n (quant w h k n x) (fun i => bump (h+k) F i/radix k) := by
    apply digits_of_get hf.lt
    intro i hi
    rw [hf.get hi,mul_one,digit_shift (D.limit i hi)]
  have hz (i : ℕ) (hi : i< n) : bump (h+k) F i/radix k<2*radix h := by
    rw [Nat.div_lt_iff_lt_mul (radix_pos _),mul_assoc,← radix_add]
    exact D.limit _ hi
  apply (signed_of_digs hl hg hz).congr
  intro i hi
  have he := quant_one (k:=k) (D.limits i hi).1
  omega

lemma quant_error (k : ℕ) (F : ℕ → ℤ) (i : ℕ) :
    (F i-(radix k:ℤ)*quantZ k F i).natAbs<radix k := by
  have he := Int.emod_add_mul_ediv (F i) (radix k)
  have hp : (0:ℤ)<radix k := by exact_mod_cast radix_pos k
  have h₁ := Int.emod_nonneg (F i) hp.ne'
  have h₂ := Int.emod_lt_of_pos (F i) hp
  unfold quantZ
  omega

end PL01.Family.TwoQuery.Slate
