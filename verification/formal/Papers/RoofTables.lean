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

theorem resistance (hn : 0<N) (hd : 0<δ) (he : p=δ^2/(1+δ^2)) :
    bottom N δ ≤ random p N := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : 0 < 1/δ^2 := by positivity
  have hv : p=1/(1+1/δ^2) := by rw [he];field_simp;ring
  rw [hv,bottom,total_weight]
  have hh := (linear_lower h n).trans (lower h n)
  simpa only [div_div_eq_mul_div,div_one] using hh

theorem lots (hn : 2≤N) (hd : 0<δ) (hu : δ≤1/4)
    (he : p=δ^2/(1+δ^2)) (hg : Grid δ r k) :
    bottom N δ ≤ random p N ∧ random p N ≤ Wm p N (budget N k) ∧
      Wm p N (budget N k) ≤ top N δ r := by
  refine ⟨resistance (by omega) hd he,?_,(many_tables hn hd hu he hg).2⟩
  exact le_csInf ⟨_,many hn hd hu he hg⟩ (fun _ h => finite_upper (by omega) hd he h)

lemma mesh (hd : 0<δ) (hu : δ≤1/4) (k : ℕ) :
    Grid δ (max (√δ) (1/2^k)) k := by
  refine ⟨lt_max_of_lt_left (by positivity),max_le ?_ ?_,le_max_left _ _,le_max_right _ _⟩
  · exact Real.sqrt_le_one.mpr (by linarith)
  exact one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) |>.trans
    (by norm_num)

lemma refine_grid (hd : 0<δ) (hu : δ≤1/4) : ∃ k, Grid δ (√δ) k := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0<√δ by positivity)
    (by norm_num : (1:ℝ)/2<1)
  rw [one_div,inv_pow,←one_div] at hk
  exact ⟨k,(max_eq_left hk.le) ▸ mesh hd hu k⟩

end PL01.Family.Oracle.Ill.Roof
