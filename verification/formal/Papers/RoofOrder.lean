import Papers.RoofLower
import Papers.RoofAtoms
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Fixed
variable {δ : ℝ} {N m : ℕ}

def exponent (N : ℕ) : ℝ := 3/2+chi N/8

lemma order_range (hn : 2≤N) : exponent N ∈ Icc (0:ℝ) 2 := by
  have h := Coin.Fixed.exp_pos N (schedule N)
  rw [Coin.Fixed.total hn] at h
  unfold exponent
  constructor <;> linarith only [h.1,h.2]

lemma order_eq (hd : 0<δ) (N : ℕ) :
    δ^3*(√δ)^(chi N/2)=(δ^2)^(exponent N) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul hd.le,←Real.rpow_natCast_mul hd.le,
    ←Real.rpow_natCast (x:=δ) 3,←Real.rpow_add hd]
  congr 1
  unfold exponent
  norm_num
  ring

lemma power_compare (hn : 2≤N) (hp : 0<p) (hu : p≤1)
    (hd : 0<δ) (hv : δ^2 ≤ 2*p) :
    p^2 ≤ p^(exponent N) ∧ δ^3*(√δ)^(chi N/2) ≤ 4*p^(exponent N) := by
  have hh := order_range hn
  constructor
  · simpa using Real.rpow_le_rpow_of_exponent_ge hp hu hh.2
  rw [order_eq hd]
  apply (Real.rpow_le_rpow (sq_nonneg _) hv hh.1).trans
  rw [Real.mul_rpow (by norm_num) hp.le]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hh.2).trans (by norm_num)

end PL01.Family.Oracle.Ill.Roof
