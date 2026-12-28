import Papers.GroveDivide
import Papers.SlateSqrt
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g α β : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}
def divisor (A : Grid) (X Y : Box) :=
  positive A Y+min (positive A Y) (positive A X*A.unit/positive A Y)
def root (A : Grid) (X Y : Box) : Box :=
  let v := inflate A Y (sub A X (mul A Y Y)) (divisor A X Y)
  {v with ok := v.ok && decide (0<positive A X) && decide (0<positive A Y)}

lemma divisor_bound (hd : Context A z x) (hx : Fits A z x X f)
    (hy : Fits A z x Y g) (px : 0<positive A X) (py : 0<positive A Y) :
    (divisor A X Y:ℝ)≤(A.unit:ℝ)*‖Complex.sqrt f+g‖ := by
  let t := min (positive A Y) (positive A X*A.unit/positive A Y)
  have hp : t^2≤positive A X*A.unit := by
    rw [sq]
    exact (Nat.mul_le_mul (min_le_right _ _) (min_le_left _ _)).trans (Nat.div_mul_le_self ..)
  have h : (t:ℝ)≤A.unit*(Complex.sqrt f).re := by
    have hh : (t:ℝ)^2≤positive A X*(A.unit:ℝ) := by exact_mod_cast hp
    have he := (hx.pos hd px).trans (mul_le_mul_of_nonneg_left (sqrt_ge f) A.up_real.le)
    have hn := mul_nonneg A.up_real.le (sqrt_pos f)
    nlinarith [mul_le_mul_of_nonneg_right he A.up_real.le]
  rw [Plane.divisor,Nat.cast_add]
  exact (add_le_add (hy.pos hd py) h).trans (by
    rw [add_comm,← mul_add,← Complex.add_re]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) A.up_real.le)

lemma Fits.flag (H : Fits A z x X f) (b : Bool) :
    Fits A z x {X with ok:=b} f := by
  obtain ⟨F,h,e⟩ := H
  exact ⟨F,h,e⟩

lemma Safe.root (hd : Context A z x) (hx : Safe A z x X f)
    (hy : Safe A z x Y g) :
    Safe A z x (root A X Y) (Complex.sqrt f) := by
  intro h
  simp only [Plane.root,Plane.inflate,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hu,hv⟩,hb⟩,hp⟩,hq⟩ := h
  have h0 : X.ok=true := by simp only [Plane.sub,Bool.and_eq_true] at hv; exact hv.1.1
  have hb' := divisor_bound hd (hx h0) (hy hu) hp hq
  unfold Plane.root
  apply Fits.flag
  apply (hy hu).inflate (hx.sub hd (Safe.mul hd hy hy) hv) hd hb
  apply (mul_le_mul_of_nonneg_right hb' (norm_nonneg _)).trans
  rw [mul_assoc,← norm_mul,← sq_sub_sq,sqrt_sq,sq]


end PL01.Family.TwoQuery.Slate.Plane
