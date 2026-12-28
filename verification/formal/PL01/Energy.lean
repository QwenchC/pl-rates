import PL01.SmoothSup
/-! The quadratic model at a minimum. A polynomial positivity argument
avoids any assumption on dimension or existence of eigenvectors. -/
open Set Filter Real
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : E →L[ℝ] E} {p h : ℝ}

structure Model (H : E →L[ℝ] E) (p : ℝ) : Prop where
  pos : 0 < p
  sym : ∀ x y, ⟪H x,y⟫ = ⟪H y,x⟫
  nn : ∀ x, 0 ≤ ⟪H x,x⟫
  up : ∀ x, ‖H x‖^2 ≤ ⟪H x,x⟫
  low : ∀ x, p*⟪H x,x⟫ ≤ ‖H x‖^2

lemma decreasing_of_bounded_convex {f : ℕ → ℝ} (c : ℝ) (hc : ∀ n, f n ≤ c)
    (hd : ∀ n, f (n+1)-f n ≤ f (n+2)-f (n+1)) : f 1 ≤ f 0 := by
  by_contra! he
  let s := f 1-f 0
  have hs : 0 < s := sub_pos.mpr he
  have h₁ (n : ℕ) : s ≤ f (n+1)-f n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (hd n)
  have h₂ (n : ℕ) : f 0+n*s ≤ f n := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      linarith only [h₁ n,ih]
  obtain ⟨n,hn⟩ := exists_nat_gt ((c-f 0)/s)
  linarith only [h₂ n,hc n,(div_lt_iff₀ hs).mp hn]

namespace Model
variable (B : Model H p)
include B

lemma lip (x : E) : ‖H x‖ ≤ ‖x‖ := by
  have h := (B.up x).trans (real_inner_le_norm _ _)
  nlinarith only [h,norm_nonneg (H x),norm_nonneg x]

lemma adj (x y : E) : ⟪H x,y⟫ = ⟪x,H y⟫ := (B.sym x y).trans (real_inner_comm _ _)

lemma second (x : E) :
    ‖H (H x)‖^2-p*⟪H (H x),H x⟫ ≤ ‖H x‖^2-p*⟪H x,x⟫ := by
  let g : E → ℝ := fun z => ‖H z‖^2-p*⟪H z,z⟫
  have h₁ (u : E) : g (H u)-g u ≤ g (H (H u))-g (H u) := by
    have h := B.low (u-H (H u))
    rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,norm_sub_sq_real] at h
    rw [B.sym (H (H u)) u,real_inner_comm (H (H u)) (H u),
      ← B.adj (H u) (H (H u)),real_inner_self_eq_norm_sq] at h
    unfold g
    linarith only [h]
  let u := fun n : ℕ => H^[n] x
  have h₂ (n : ℕ) : u (n+1)=H (u n) := Function.iterate_succ_apply' _ _ _
  have h₃ (n : ℕ) : ‖u n‖ ≤ ‖x‖ := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [h₂]
      exact (B.lip _).trans ih
  exact decreasing_of_bounded_convex (f:=fun n => g (u n)) (‖x‖^2)
    (fun n => (sub_le_self _ (mul_nonneg B.pos.le (B.nn _))).trans
      (pow_le_pow_left₀ (norm_nonneg _) ((B.lip _).trans (h₃ n)) 2))
    (fun n => by rw [h₂ (n+1),h₂ n];exact h₁ _)

lemma cubic (x : E) :
    ⟪H (H x),H x⟫ ≤ (1+p)*‖H x‖^2-p*⟪H x,x⟫ := by
  have h := B.low (x-H x)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,norm_sub_sq_real,
    B.sym (H x) x,real_inner_self_eq_norm_sq,real_inner_comm (H (H x)) (H x)] at h
  linarith only [h,B.second x]

lemma energy (x : E) (hh : 0 < h) :
    ⟪H (x-h • H x),x-h • H x⟫ ≤ scRate p h * ⟪H x,x⟫ := by
  rw [map_sub,map_smul,inner_sub_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,B.sym (H x) x,real_inner_self_eq_norm_sq]
  have h1 := mul_le_mul_of_nonneg_left (B.cubic x) (sq_nonneg h)
  unfold scRate
  rcases le_total (h-1) (1-p*h) with hl|hl
  · rw [max_eq_left hl]
    linarith only [h1,mul_le_mul_of_nonneg_left (B.low x)
      (mul_nonneg hh.le (sub_nonneg.mpr hl))]
  · rw [max_eq_right hl]
    linarith only [h1,mul_le_mul_of_nonneg_left (B.up x)
      (mul_nonneg hh.le (sub_nonneg.mpr hl))]

lemma diff (x y : E) :
    ⟪H x,x⟫-⟪H y,y⟫ ≤ ‖x-y‖*(‖x‖+‖y‖) := by
  have he : ⟪H x,x⟫-⟪H y,y⟫ = ⟪H (x-y),x+y⟫ := by
    rw [map_sub,inner_sub_left,inner_add_right,inner_add_right,B.sym x y]
    ring
  rw [he]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul (B.lip _) (norm_add_le x y) (norm_nonneg _) (norm_nonneg _))

#print axioms Model.energy
end Model
end PL01
