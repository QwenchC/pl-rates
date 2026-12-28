import Papers.AllGrid
/-! Paper II §11. Degree-two Bernstein subdivision with the exact graded midpoints. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Interp.Table
variable {n k : ℕ} {a m t : ℝ} {q : ℕ → ℝ}
variable {A : Fin (n+1) → Fin (n+1) → ℝ} {d : Fin (n+1) → Site E}
variable {Y : Fin (n+1) → ℕ → E} {X : Fin (n+1) → ℝ → E}

variable {x y : E} {u v e : ℝ} {s : Site E}

omit [CompleteSpace E] in
lemma split_middle (hl : s.test m x ≤ u^2*e) (hr : s.test m y ≤ v^2*e)
    (h : Middle m e s u v x y) (ht : t ∈ Icc (0:ℝ) 1) :
    Middle m e s u ((1-t)*u+t*v) x (line x y t) ∧
    Middle m e s ((1-t)*u+t*v) v (line x y t) y := by
  have h1 : line x y t - x = t • (y-x) := by simp [line]
  have h2 : y - line x y t = (1-t) • (y-x) := by rw [line,sub_smul,one_smul,sub_add_eq_sub_sub]
  unfold Middle at *
  rw [Site.test_line,h1,h2,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs]
  have ht' := sub_nonneg.mpr ht.2
  constructor
  · linear_combination mul_le_mul_of_nonneg_left h ht.1 +
      2 * mul_le_mul_of_nonneg_left hl ht'
  · linear_combination mul_le_mul_of_nonneg_left h ht' +
      2 * mul_le_mul_of_nonneg_left hr ht.1

omit [CompleteSpace E] in
lemma split_speed (hs : ‖y-x‖ ≤ (u-v)*e) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖line x y t-x‖ ≤ (u-((1-t)*u+t*v))*e ∧
    ‖y-line x y t‖ ≤ (((1-t)*u+t*v)-v)*e := by
  have h1 : line x y t - x = t • (y-x) := by simp [line]
  have h2 : y - line x y t = (1-t) • (y-x) := by rw [line,sub_smul,one_smul,sub_add_eq_sub_sub]
  rw [h1,h2,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hs ht.1]
  · linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ht.2)]

def portion (j : ℕ) := (4*(j:ℝ)+1)/(8*(j:ℝ)+4)
lemma portion_mem (j : ℕ) : portion j ∈ Icc (0:ℝ) 1 := by
  refine ⟨by unfold portion; positivity,?_⟩
  rw [portion,div_le_iff₀ (by positivity)]
  linarith only [Nat.cast_nonneg (α:=ℝ) j]

def divide (Y : Fin (n+1) → ℕ → E) (i : Fin (n+1)) (j : ℕ) :=
  if j%2=0 then Y i (j/2) else line (Y i (j/2)) (Y i (j/2+1)) (portion (j/2))

omit [CompleteSpace E] in
lemma even_point (Y : Fin (n+1) → ℕ → E) (i : Fin (n+1)) (j : ℕ) :
    divide Y i (2*j) = Y i j := by simp [divide]

omit [CompleteSpace E] in
lemma odd_point (Y : Fin (n+1) → ℕ → E) (i : Fin (n+1)) (j : ℕ) :
    divide Y i (2*j+1) = line (Y i j) (Y i (j+1)) (portion j) := by
  rw [divide,ite_eq_right (by omega),show (2*j+1)/2=j by omega]

lemma even_time (k j : ℕ) : nodeTime (2*k) (2*j) = nodeTime k j := by
  simp only [nodeTime,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]

lemma odd_time (hk : 0<k) (j : ℕ) : nodeTime (2*k) (2*j+1) =
    (1-portion j)*nodeTime k j+portion j*nodeTime k (j+1) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  simp only [portion,nodeTime,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

end Interp.Table
end PL01.Family
