import Papers.SpireGame
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}
universe u₁
variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {F : Smooth E} {P : E → ℝ → E}
open Interp

variable (W : Walks (δ^2) 0 (Coin.site F) P) (hd : 0<δ)
include W hd

lemma shift_lip (Z : E) (hx : x∈Set.Icc (0:ℝ) 1) (hy : y∈Set.Icc (0:ℝ) 1) :
    ‖shift δ F P Z x-shift δ F P Z y‖≤δ*dur (Coin.site F Z)*|x-y| := by
  have h := W.travel Z x hx y hy
  have h₁ := W.nn Z
  rw [radius_eq h₁ hd,←mul_div_assoc,le_div_iff₀ hd] at h
  rw [shift,shift,←smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (sq_pos_of_pos hd)]
  linear_combination δ*h

omit hd in
lemma shift_paid (Z Y : E) (hx : x∈Set.Icc (0:ℝ) 1) :
    (δ*dur (Coin.site F Z))^2/2*(1-x^2)≤δ^2*fee F Z Y+⟪negGrad F Y,shift δ F P Z x⟫ := by
  have h := W.test Z x hx Y
  rw [Site.test,site_rest,site_rest,site_tip,
    show (Coin.site F Y).g= -negGrad F Y by simp [Coin.site,negGrad],inner_neg_left,
    inner_sub_right,zero_div,zero_mul,sub_zero] at h
  rw [mul_pow,mul_div_assoc,dur_sq (W.nn Z),site_rest,fee,shift,real_inner_smul_right]
  simp only [tip,inner_sub_right]
  linear_combination δ^2*h

lemma test (D : Mat N) (hk : k≤N) :
    Saddle.Test (vectors F D) δ (high δ F D k) (allGaps k D (record F D) (losses F D))
      (shift δ F P (positions F D k)) := by
  constructor
  · simp [shift,W.tip,site_tip,tip]
  · exact fun _ hx _ hy => shift_lip W hd _ hx hy
  intro u hu i
  rw [paid_read hk]
  exact shift_paid W _ _ hu

omit hd in
lemma height_read (hF : Fixed.State F δ) (D : Mat N) (hk : k≤N) :
    high δ F D k^2/2=1-δ^2*(debitAt k D (record F D)+charges (losses F D) k) := by
  rw [high,mul_pow,mul_div_assoc,dur_sq (W.nn _),site_rest,debit_read hk,mul_sub,hF.norm]
  ring

omit W in
lemma high_nn (D : Mat N) (F : Smooth E) (k : ℕ) : 0≤high δ F D k :=
  mul_nonneg hd.le (sqrt_nonneg _)

end PL01.Family.Coin.Fixed.Core.Star
