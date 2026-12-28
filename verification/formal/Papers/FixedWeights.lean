import Papers.FixedReserve
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

def half := √(1/2)
def node (n i : ℕ) := if i=n then half else 1
def tailSum (n i : ℕ) := if i=n then 0 else (n:ℝ)-1-i+half
def shiftRate (n : ℕ) (α : ℝ) (i : ℕ) := (1-α)*tailSum n i/tailSum n 0
def factor (n : ℕ) (α : ℝ) := 2+(1-α)/tailSum n 0
def mult (n : ℕ) (α : ℝ) (i : ℕ) := (1-shiftRate n α i)⁻¹
def Mode (α : ℝ) := α=0 ∨ α=1

lemma mid : half ∈ Icc (1/2:ℝ) 1 := by
  unfold half
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by norm_num⟩

lemma node_bounds (n i : ℕ) : node n i ∈ Icc (0:ℝ) 1 := by
  rw [node]; split
  · exact ⟨by linarith only [mid.1],mid.2⟩
  exact ⟨zero_le_one,le_rfl⟩

lemma room (hi : i<n) : tailSum n i ∈ Icc (1/2:ℝ) ((n:ℝ)-i) := by
  rw [tailSum,ite_eq_right hi.ne]
  have hu : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  exact ⟨by linarith only [mid.1,hu],by linarith only [mid.2]⟩

lemma base_pos (hn : 0 < n) : 0 < tailSum n 0 := by linarith only [(room hn).1]

lemma split (hi : i<n) : tailSum n i=node n (i+1)+tailSum n (i+1) := by
  rw [tailSum,ite_eq_right hi.ne,tailSum,node]
  by_cases he : i+1=n
  · rw [ite_eq_left he,ite_eq_left he,←he,Nat.cast_add,Nat.cast_one]
    ring
  rw [ite_eq_right he,ite_eq_right he,Nat.cast_add,Nat.cast_one]
  ring

lemma split_rate (hi : i<n) (α : ℝ) :
    shiftRate n α i-shiftRate n α (i+1)=(factor n α-2)*node n (i+1) := by
  unfold shiftRate factor
  rw [split hi]
  ring

lemma rate_zero (hn : 0<n) (α : ℝ) : shiftRate n α 0=1-α := by
  rw [shiftRate,mul_div_cancel_right₀ _ (base_pos hn).ne']

lemma less (ha : Mode α) (hi : 1 ≤ i) (ht : i<n) :
    0 ≤ shiftRate n α i ∧ shiftRate n α i<1 := by
  have hd := base_pos (lt_of_lt_of_le Nat.zero_lt_one (hi.trans ht.le))
  rw [shiftRate]
  rcases ha with h|h
  · rw [h,sub_zero,one_mul]
    refine ⟨div_nonneg (by linarith only [(room ht).1]) hd.le,(div_lt_one hd).mpr ?_⟩
    have hj : (1:ℝ) ≤ i := by exact_mod_cast hi
    rw [tailSum,ite_eq_right ht.ne,tailSum,ite_eq_right (by omega : 0≠n),Nat.cast_zero]
    linarith
  rw [h,sub_self,zero_mul,zero_div]
  exact ⟨le_rfl,zero_lt_one⟩

end Coin.Fixed
end PL01.Family
