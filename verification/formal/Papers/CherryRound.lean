import Papers.CherryProfit
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ x y u s t : ℝ}
universe e
open Interp
variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {P : E} {r : Profile N} {D H Y : Mat N}

variable {i j n : ℕ} {l : Ix N}
variable {m : Mix N}

def Close (D H : Mat N) (ε : ℝ) :=
  ∀ i j, j < i → |D i j-H i j| ≤ ε

lemma many (i : ℕ) :
    5*radius i+(∑ j ∈ Finset.range (i+1), 16*radius j) ≤ 5*radius (i+1) := by
  have h (n : ℕ) : 4*(∑ j ∈ Finset.range n, radius j)=radius n-2 := by
    induction n with
    | zero => simp [radius]
    | succ i ih =>
      rw [Finset.sum_range_succ,mul_add,ih,radius,radius,pow_succ]
      ring
  rw [←Finset.mul_sum]
  have ht : radius (i+1)=5*radius i := by unfold radius;rw [pow_succ];ring
  linarith only [h (i+1),ht]

lemma Close.entry (hu : Close D H x) (hi : i ≤ N) (hj : j < i) :
    |lift D i j-lift H i j| ≤ x := by
  let a : Ix N := ⟨i,by omega⟩
  let b : Ix N := ⟨j,by omega⟩
  have ht : b < a := hj
  change |lift D a.val b.val-lift H a.val b.val| ≤ x
  rw [lift_val,lift_val]
  exact hu a b ht

omit [CompleteSpace E] in
lemma term (hd : 0 < δ) (hx : 0 ≤ x) {c d : ℝ} (hc : |c| ≤ 3) (he : |c-d| ≤ x)
    {u v : E} (hv : δ*‖v‖ ≤ radius j) (h : δ*‖u-v‖ ≤ x*(5*radius j)) :
    δ*‖c • u-d • v‖ ≤ x*(16*radius j) := by
  rw [show c • u-d • v=c • (u-v)+(c-d) • v by module]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd.le).trans
  rw [norm_smul,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs]
  linarith only [mul_le_mul hc h (by positivity) (by norm_num),
    mul_le_mul he hv (by positivity) hx]

lemma separation (hd : 0 < δ) (h : Fixed.State F δ) (hx : 0 ≤ x)
    (hD : Modest D) (hH : Modest H) (hu : Close D H x) (hi : i ≤ N) :
    δ*‖positions F D i-positions F H i‖ ≤ x*(5*radius i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero =>
      simp only [positions,start_run,sub_self,norm_zero,mul_zero]
      exact mul_nonneg hx (mul_nonneg (by norm_num) (radius_pos _).le)
    | succ i =>
      simp only [positions,Core.move,add_sub_add_comm]
      apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd.le).trans
      rw [mul_add]
      apply le_trans _ (mul_le_mul_of_nonneg_left (many i) hx)
      rw [mul_add]
      refine add_le_add ((mul_le_mul_of_nonneg_left (contract h hd _ _) hd.le).trans
        (ih i (by omega) (by omega))) ?_
      unfold place
      rw [←Finset.sum_sub_distrib]
      apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hd.le).trans
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hl := Finset.mem_range.mp hj
      exact term hd hx (hD.entry hi hl) (hu.entry hi hl)
        (grad_bound hd h hH (by omega : j ≤ N)) ((mul_le_mul_of_nonneg_left
          (neg_lip F (positions F D j) (positions F H j)) hd.le).trans (ih j hl (by omega)))

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
