import Papers.LaurelDual
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Finset
variable {N i j k : ℕ} {δ x y a b e t : ℝ} {p q : Ix N} {D M W : Mat N}
  {A : Jet (Ix N)} {h : ℕ → ℝ}
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E}
open Interp

def radius (i : ℕ) : ℝ := 2*5^i
def Modest (D : Mat N) := ∀ i j, j < i → |D i j| ≤ 3
lemma radius_pos (i : ℕ) : 0 < radius i := by unfold radius; positivity

lemma capacity (i : ℕ) :
    radius i+(∑ j ∈ Finset.range (i+1), 3*radius j) ≤ radius (i+1) := by
  have h (n : ℕ) : 4*(∑ j ∈ Finset.range n, radius j)=radius n-2 := by
    induction n with
    | zero => simp [radius]
    | succ i ih =>
      rw [sum_range_succ,mul_add,ih,radius,radius,pow_succ]
      ring
  rw [←mul_sum]
  have ht : radius (i+1)=5*radius i := by unfold radius;rw [pow_succ];ring
  linarith only [h (i+1),ht,radius_pos i]

lemma start_bound (hd : 0 < δ) (h : Fixed.State F δ) :
    δ*‖negGrad F 0‖ ≤ radius 0 := by
  obtain ⟨_,hw⟩ := h.law.walk (sq_pos_of_pos hd)
  have hh := hw.nn 0
  rw [site_rest,credit,real_inner_self_eq_norm_sq] at hh
  apply le_of_sq_le_sq _ (radius_pos 0).le
  rw [mul_pow,radius,pow_zero]
  linarith only [h.norm,mul_nonneg (sq_nonneg δ) hh]

lemma tip_small (hd : 0 < δ) (h : Fixed.State F δ) (z : E) :
    ‖negGrad F (tip F z)‖ ≤ ‖negGrad F z‖ := by
  have hc := h.law.coco (sq_pos_of_pos hd) z (tip F z)
  rw [show tip F z-z=negGrad F z by rw [tip,add_sub_cancel_left],
    inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real] at hc
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [hc,sq_nonneg ‖negGrad F (tip F z)-negGrad F z‖,
    norm_sub_sq_real (negGrad F (tip F z)) (negGrad F z)]

lemma local_step (hd : 0 < δ) (h : Fixed.State F δ) (z y : E) :
    ‖negGrad F (tip F z+y)‖ ≤ ‖negGrad F z‖+‖y‖ := by
  have hz := neg_lip F (tip F z+y) (tip F z)
  rw [add_sub_cancel_left] at hz
  linarith only [hz,tip_small hd h z,norm_le_norm_sub_add (negGrad F (tip F z+y))
    (negGrad F (tip F z))]

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
