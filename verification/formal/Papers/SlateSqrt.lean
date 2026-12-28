import Papers.SlateWiden
import Mathlib.Analysis.RCLike.Sqrt
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}

lemma sqrt_sq (f : ℂ) : (Complex.sqrt f)^2=f := by
  rw [Complex.sqrt,← Complex.cpow_mul_nat]
  norm_num
lemma sqrt_pos (f : ℂ) : 0≤(Complex.sqrt f).re := by
  rw [Complex.sqrt_eq_real_add_ite]
  split <;> simp <;> positivity
lemma sqrt_ge (f : ℂ) : f.re≤(Complex.sqrt f).re^2 := by
  have he := congrArg Complex.re (sqrt_sq f)
  rw [sq,Complex.mul_re] at he
  nlinarith [sq_nonneg (Complex.sqrt f).im]

def Grid.divisor (A : Grid) (X Y : Jet) :=
  A.positive Y+min (A.positive Y) (A.positive X*A.unit/A.positive Y)
def Grid.root (A : Grid) (X Y : Jet) : Jet :=
  let v := A.inflate Y (A.sub X (A.mul Y Y)) (A.divisor X Y)
  {v with ok := v.ok && decide (0<A.positive X) && decide (0<A.positive Y)}

lemma divisor_bound (S : A.Small) (hd : Domain A z U) (hx : Encloses A z U X f)
    (hy : Encloses A z U Y g) (px : 0<A.positive X) (py : 0<A.positive Y) :
    (A.divisor X Y:ℝ)≤(A.unit:ℝ)*‖Complex.sqrt f+g‖ := by
  let t := min (A.positive Y) (A.positive X*A.unit/A.positive Y)
  have hp : t^2≤A.positive X*A.unit := by
    rw [sq]
    exact (Nat.mul_le_mul (min_le_right _ _) (min_le_left _ _)).trans (Nat.div_mul_le_self ..)
  have h : (t:ℝ)≤A.unit*(Complex.sqrt f).re := by
    have hh : (t:ℝ)^2≤A.positive X*(A.unit:ℝ) := by exact_mod_cast hp
    have he := (hx.pos S hd px).trans (mul_le_mul_of_nonneg_left (sqrt_ge f) A.up_real.le)
    have hn := mul_nonneg A.up_real.le (sqrt_pos f)
    nlinarith [mul_le_mul_of_nonneg_right he A.up_real.le]
  rw [Grid.divisor,Nat.cast_add]
  exact (add_le_add (hy.pos S hd py) h).trans (by
    rw [add_comm,← mul_add,← Complex.add_re]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) A.up_real.le)

lemma Encloses.flag (H : Encloses A z U X f) (b : Bool) :
    Encloses A z U {X with ok:=b} f := by
  obtain ⟨F,G,h,e⟩ := H
  exact ⟨F,G,⟨h.val,h.lin⟩,e⟩

lemma Correct.root (S : A.Small) (hd : Domain A z U) (hx : Correct A z U X f)
    (hy : Correct A z U Y g) :
    Correct A z U (A.root X Y) (Complex.sqrt f) := by
  intro h
  simp only [Grid.root,Grid.inflate,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hu,hv⟩,hb⟩,hp⟩,hq⟩ := h
  have h0 : X.ok=true := by simp only [Grid.sub,Bool.and_eq_true] at hv; exact hv.1.1.1
  have hb' := divisor_bound S hd (hx h0) (hy hu) hp hq
  unfold Grid.root
  apply Encloses.flag
  apply (hy hu).inflate (hx.sub (Correct.mul S hd hy hy) hv) hd hb
  apply (mul_le_mul_of_nonneg_right hb' (norm_nonneg _)).trans
  rw [mul_assoc,← norm_mul,← sq_sub_sq,sqrt_sq,sq]

end PL01.Family.TwoQuery.Slate
