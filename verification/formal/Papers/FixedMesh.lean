import Papers.FixedGain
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

def den (n : ℕ) : ℕ := 4*25^n
def ratio (n : ℕ) : ℝ := (den n:ℝ)/(1+(den n:ℝ))
def power (n : ℕ) : ℝ := 1/(2*((den n:ℝ)+1))
def mark (n j : ℕ) := 1-ratio n^j

lemma den_pos (n : ℕ) : (1:ℝ) ≤ den n := by
  have hn : 0<den n := by unfold den; positivity
  exact_mod_cast hn

lemma ratio_mid (n : ℕ) : 0<ratio n ∧ ratio n<1 := by
  have hn := den_pos n
  unfold ratio
  exact ⟨div_pos (by linarith) (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩

lemma power_range (n : ℕ) : 0<power n ∧ power n ≤ 1/4 := by
  exact ⟨by unfold power;positivity,one_div_le_one_div_of_le (by norm_num)
    (by linarith only [den_pos n])⟩

lemma mark_range (n j : ℕ) : mark n j ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hp,hs⟩ := ratio_mid n
  exact ⟨sub_nonneg.mpr (pow_le_one₀ hp.le hs.le),sub_le_self _ (by positivity)⟩

lemma mark_diff (n j : ℕ) :
    (mark n (j+1)-mark n j)*(4*25^n) = 1-mark n (j+1) := by
  have hn : (den n:ℝ) = 4*25^n := by unfold den;push_cast;rfl
  rw [←hn,mark,mark,pow_succ]
  unfold ratio
  field_simp
  ring

def Test (F : Smooth E) (x D₀ : E) (n : ℕ) (e t : ℝ) :=
  (1-t)*gain F x D₀ t ≤ 2*25^n*value F x D₀ t+e

lemma one_mark (h : Supports F) (he : 0 ≤ e)
    (hh : Test F x D₀ n e (mark n (j+1))) :
    value F x D₀ (mark n (j+1)) ≤ 2*value F x D₀ (mark n j)+e := by
  unfold Test at hh
  have hv := chord h x D₀ (mark n (j+1)) (mark n j)
  rw [←mark_diff n j] at hh
  have ht : 1 ≤ (25:ℝ)^n := one_le_pow₀ (by norm_num)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2*25^n)
  linarith only [hh,mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ)≤4*25^n),
    mul_le_mul_of_nonneg_right ht he,he]

end Coin.Fixed
end PL01.Family
