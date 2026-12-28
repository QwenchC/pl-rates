import Papers.GrovePower
import Papers.SlateAnchor
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g α β : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}
variable {m : ℕ}
def tiny (A : Grid) (m n : ℕ) := constant A (cAt A.unit m n) 98
def quarter (A : Grid) := add A (tiny A 1 2) (tiny A 1 3)
def anchor (A : Grid) (m n : ℕ) : Box :=
  if 2*m≤ n then tiny A m n
  else if 2*n≤ m then sub A (add A (Plane.quarter A) (Plane.quarter A) ) (tiny A n m)
  else if m≤ n then sub A (Plane.quarter A) (tiny A (n-m) (n+m))
  else add A (Plane.quarter A) (tiny A (m-n) (m+n))

namespace Context
variable (S : Context A z x)
include S
lemma tiny (hm : 2*m≤ n) (hn : 0< n) :
    Safe A z x (tiny A m n) ((Real.arctan ((m:ℝ)/n):ℝ):ℂ) := by
  apply S.toRoom.fixed
  rw [← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_natCast,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact_mod_cast arc_fixed hm hn (radix_mono S.bits)
lemma quarter : Safe A z x (Plane.quarter A) ((Real.arctan 1:ℝ):ℂ) := by
  rw [Real.arctan_one,← Real.arctan_inv_2_add_arctan_inv_3,Complex.ofReal_add]
  simpa [Plane.quarter] using (S.tiny (z:=z) (x:=x) (m:=1) (n:=2) (by decide) (by decide)).add S
    (S.tiny (m:=1) (n:=3) (by decide) (by decide))
lemma anchor (m : ℕ) (hn : 0< n) :
    Safe A z x (anchor A m n) ((Real.arctan ((m:ℝ)/n):ℝ):ℂ) := by
  unfold Plane.anchor
  split
  next h => exact S.tiny h hn
  next h =>
    split
    next h' =>
      have hm : 0< m := by omega
      have he := Real.arctan_inv_of_pos (show 0<(m:ℝ)/n by positivity)
      rw [inv_div] at he
      have hu : Real.arctan ((m:ℝ)/n)=Real.arctan 1+Real.arctan 1-Real.arctan ((n:ℝ)/m) := by
        rw [Real.arctan_one];linarith
      rw [hu,Complex.ofReal_sub,Complex.ofReal_add]
      exact (S.quarter.add S S.quarter).sub S (S.tiny h' (by omega))
    split
    next h' =>
      rw [angle_raise h' hn,Complex.ofReal_sub]
      exact S.quarter.sub S (S.tiny (by omega) (by omega))
    next h' =>
      rw [angle_reduce (le_of_not_ge h') hn,Complex.ofReal_add]
      exact S.quarter.add S (S.tiny (by omega) (by omega))
end Context


end PL01.Family.TwoQuery.Slate.Plane
