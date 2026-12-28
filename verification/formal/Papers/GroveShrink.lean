import Papers.GroveProgram
import Papers.SlateVerdict
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g : ℂ}
set_option maxRecDepth 4000

def reduced (d : ℕ) (F : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i<d then F i/(radix i:ℤ) else 0
def budget (d : ℕ) (F : ℕ → ℤ) (i : ℕ) : ℕ :=
  if i<d then 1 else (F i).natAbs/radix i+1
def write (d : ℕ) (F : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | k+1 => write d F k+bump 192 (reduced d F) k*radix 512^k
def space (d : ℕ) (F : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | k+1 => space d F k+budget d F k
def copy (A : Grid) (F : ℕ → ℤ) :=
  write A.d F A.d+radix 192*(repeatOnes 512 (size A)-repeatOnes 512 A.d)

lemma space_eq (d : ℕ) (F : ℕ → ℤ) (n : ℕ) :
    space d F n=∑ i∈range n,budget d F i := by
  induction n with
  | zero => simp [space]
  | succ n ih => rw [space,ih,sum_range_succ]
lemma write_eq (d : ℕ) (F : ℕ → ℤ) (n : ℕ) :
    write d F n=encode 512 n (bump 192 (reduced d F)) := by
  induction n with
  | zero => simp [write,encode]
  | succ n ih => rw [write,ih,encode_step]
lemma Room.first (S : Room A) : A.d≤lim A := by
  have h : 1≤A.n := S.n
  exact le_trans (by omega : A.d≤2*A.d) (by
    simpa [lim,Grid.cols] using Nat.mul_le_mul_right (2*A.d) h)
lemma Room.first' (S : Room A) : A.d≤ size A := S.first.trans (by unfold size;omega)
lemma reduced_range (h : Signed 512 192 n k F) (hd : d≤ n) (i : ℕ) :
    -(radix 192:ℤ)≤reduced d F i ∧ reduced d F i<(radix 192:ℤ) := by
  have hi : (0:ℤ)<radix i := by exact_mod_cast radix_pos _
  have ho : (0:ℤ)<radix 192 := by exact_mod_cast radix_pos _
  unfold reduced
  split
  next hx =>
    have he := h.limits i (hx.trans_le hd)
    have ht := mul_le_mul_of_nonneg_left (show (1:ℤ)≤radix i from hi) ho.le
    rw [Int.le_ediv_iff_mul_le hi,Int.ediv_lt_iff_lt_mul hi]
    constructor <;> linarith
  exact ⟨by omega,ho⟩
lemma copy_valid (S : Room A) (h : Signed 512 192 n k F) (hd : A.d≤ n) :
    Field A (copy A F) (reduced A.d F) := by
  have hl := reduced_range h hd
  have he : evalZ 512 (size A) (reduced A.d F)=evalZ 512 A.d (reduced A.d F) := by
    rw [evalZ,evalZ,← prefix_sum S.first' (fun i => reduced A.d F i*(radix 512:ℤ)^i)]
    apply sum_congr rfl
    intro i hi
    split
    · rfl
    next h => simp [reduced,h]
  refine ⟨⟨by decide,?_,fun i _ => hl i⟩,?_⟩
  · have hm : repeatOnes 512 A.d≤repeatOnes 512 (size A) := by
      unfold repeatOnes
      exact Nat.div_le_div_right (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (radix_pos _) S.first') _)
    rw [copy,write_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hm,
      bump_eval (by decide) (fun i _ => (hl i).1),he]
    ring
  intro i hi hz
  apply ite_eq_right
  intro he
  rw [mask,ite_eq_left (he.trans_le S.first),below,
    Nat.mod_eq_of_lt (by omega : i<2*A.d),ite_eq_left he] at hz
  contradiction

end PL01.Family.TwoQuery.Slate.Plane
