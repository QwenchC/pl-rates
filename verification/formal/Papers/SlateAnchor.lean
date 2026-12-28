import Papers.SlateAtanConst
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}

def Grid.tiny (A : Grid) (m n : ℕ) := A.constant (cAt A.unit m n) 98
def Grid.quarter (A : Grid) := A.add (A.tiny 1 2) (A.tiny 1 3)
def Grid.anchor (A : Grid) (m n : ℕ) : Jet :=
  if 2*m≤ n then A.tiny m n
  else if 2*n≤ m then A.sub (A.add A.quarter A.quarter) (A.tiny n m)
  else if m≤ n then A.sub A.quarter (A.tiny (n-m) (n+m))
  else A.add A.quarter (A.tiny (m-n) (m+n))

lemma angle_shift {r x : ℝ} (h : 0<1+r*x) :
    Real.arctan x=Real.arctan r+Real.arctan ((x-r)/(1+r*x)) := by
  have e := Real.arctan_add (show x*(-r)<1 by linarith)
  rw [Real.arctan_neg,← sub_eq_add_neg,← sub_eq_add_neg,
    show 1-x*(-r)=1+r*x by ring] at e
  linarith
lemma angle_reduce (hm : n≤ m) (hn : 0< n) :
    Real.arctan ((m:ℝ)/n)=Real.arctan 1+Real.arctan ((↑(m-n:ℕ):ℝ)/↑(m+n:ℕ)) := by
  have h := angle_shift (r:=1) (x:=(m:ℝ)/n) (by positivity)
  rw [h,Nat.cast_sub hm,Nat.cast_add,one_mul]
  congr 2
  field_simp
  ring
lemma angle_raise (hm : m≤ n) (hn : 0< n) :
    Real.arctan ((m:ℝ)/n)=Real.arctan 1-Real.arctan ((↑(n-m:ℕ):ℝ)/↑(n+m:ℕ)) := by
  have h := angle_shift (r:=1) (x:=(m:ℝ)/n) (by positivity)
  rw [h,Nat.cast_sub hm,Nat.cast_add,one_mul,sub_eq_add_neg (Real.arctan 1),← Real.arctan_neg]
  congr 2
  field_simp
  ring

namespace Grid.Small
variable (S : A.Small)
include S
lemma tiny (hm : 2*m≤ n) (hn : 0< n) :
    Correct A z U (A.tiny m n) ((Real.arctan ((m:ℝ)/n):ℝ):ℂ) := by
  apply S.constant
  rw [← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_natCast,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact_mod_cast arc_fixed hm hn (radix_mono S.scale)
lemma quarter : Correct A z U A.quarter ((Real.arctan 1:ℝ):ℂ) := by
  rw [Real.arctan_one,← Real.arctan_inv_2_add_arctan_inv_3,Complex.ofReal_add]
  simpa [Grid.quarter] using (S.tiny (z:=z) (U:=U) (m:=1) (n:=2) (by decide) (by decide)).add
    (S.tiny (m:=1) (n:=3) (by decide) (by decide))
lemma anchor (m : ℕ) (hn : 0< n) :
    Correct A z U (A.anchor m n) ((Real.arctan ((m:ℝ)/n):ℝ):ℂ) := by
  unfold Grid.anchor
  split
  next h => exact S.tiny h hn
  next h =>
    split
    next h' =>
      have hm : 0<m := by omega
      have he := Real.arctan_inv_of_pos (show 0<(m:ℝ)/n by positivity)
      rw [inv_div] at he
      have hu : Real.arctan ((m:ℝ)/n)=Real.arctan 1+Real.arctan 1-Real.arctan ((n:ℝ)/m) := by
        rw [Real.arctan_one];linarith
      rw [hu,Complex.ofReal_sub,Complex.ofReal_add]
      exact (S.quarter.add S.quarter).sub (S.tiny h' (by omega))
    split
    next h' =>
      rw [angle_raise h' hn,Complex.ofReal_sub]
      exact S.quarter.sub (S.tiny (by omega) (by omega))
    next h' =>
      rw [angle_reduce (le_of_not_ge h') hn,Complex.ofReal_add]
      exact S.quarter.add (S.tiny (by omega) (by omega))
end Grid.Small

end PL01.Family.TwoQuery.Slate
