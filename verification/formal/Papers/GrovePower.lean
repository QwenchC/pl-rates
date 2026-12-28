import Papers.GrovePulse
import Papers.SlatePower
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g α β : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}
def Box.enlarge (X : Box) (err : ℕ) (guard : Bool) : Box :=
  ⟨X.word,X.err+err,X.ok && guard⟩
lemma Fits.enlarge {e : ℕ} (he : Fits A z x X f)
    (h : (A.unit:ℝ)*‖g-f‖≤e) (guard : Bool) : Fits A z x (X.enlarge e guard) g := by
  obtain ⟨F,hv,hf⟩ := he
  refine ⟨F,hv,?_⟩
  change _≤((X.err+e:ℕ):ℝ)
  rw [Nat.cast_add,show (A.unit:ℂ)*g-value A F z x=(A.unit*f-value A F z x)+A.unit*(g-f)
    by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_natCast]
  exact add_le_add hf h

def poly (A : Grid) (X : Box) (q : ℕ) : ℕ → Box
  | 0 => nat A 0
  | n+1 => sub A (rat A 1 (2*q+1)) (mul A X (poly A X (q+1) n))
def ret (A : Grid) (X : Box) (n : ℕ) :=
  2*(total A X)^n*A.unit/(A.unit^n)+1
def phi (A : Grid) (X : Box) (q n : ℕ) :=
  (poly A X q n).enlarge (ret A X n) (X.ok && decide (2*total A X≤A.unit))

lemma Safe.poly (hd : Context A z x)
    (hx : Safe A z x X f) (q n : ℕ) : Safe A z x (poly A X q n) (series f q n) := by
  induction n generalizing q with
  | zero => simpa only [Plane.poly,series,Nat.cast_zero] using hd.toRoom.nat (z:=z) (x:=x) 0
  | succ n ih =>
    rw [Plane.poly,series]
    have hr : Safe A z x (rat A 1 (2*q+1)) (1/(↑(2*q+1:ℕ):ℂ)) := by
      simpa only [Nat.cast_one] using hd.toRoom.rat (z:=z) (x:=x) 1 (2*q+1)
    exact hr.sub hd (Safe.mul hd hx (ih (q+1)))

lemma Fits.small (H : Fits A z x X f) (hd : Context A z x)
    (h : 2*total A X≤A.unit) : ‖f‖≤1/2 := by
  have hp : 2*(total A X:ℝ)≤A.unit := by exact_mod_cast h
  exact le_of_mul_le_mul_left (by linarith [H.bound hd]) A.up_real

lemma Fits.tail (H : Fits A z x X f) (hd : Context A z x)
    (h : 2*total A X≤A.unit) (q n : ℕ) :
    (A.unit:ℝ)*‖Slate.phi q f-series f q n‖≤ret A X n := by
  apply (mul_le_mul_of_nonneg_left (phi_error q n (H.small hd h)) A.up_real.le).trans
  have hb : (2:ℝ)*total A X^n*A.unit≤(ret A X n:ℝ)*A.unit^n := by
    exact_mod_cast cast_upper (2*total A X^n*A.unit) (A.unit^n) (pow_pos A.up _)
  apply le_of_mul_le_mul_right _ (pow_pos A.up_real n)
  apply le_trans _ hb
  rw [show (A.unit:ℝ)*(2*‖f‖^n)*A.unit^n=2*(A.unit*‖f‖)^n*A.unit by rw [mul_pow];ring]
  gcongr
  exact H.bound hd

lemma Safe.series_eval (hd : Context A z x) (hx : Safe A z x X f)
    (q n : ℕ) : Safe A z x (phi A X q n) (Slate.phi q f) := by
  intro h
  simp only [Plane.phi,Box.enlarge,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (hx.poly hd q n h.1).enlarge ((hx h.2.1).tail hd h.2.2 q n) _


end PL01.Family.TwoQuery.Slate.Plane
