import Papers.SlateArc
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}

def Jet.enlarge (X : Jet) (err : ℕ) (guard : Bool) : Jet :=
  ⟨X.p,X.g,X.err+err,X.ok && guard⟩
lemma Encloses.enlarge (he : Encloses A z U X f)
    (h : (A.unit:ℝ)*‖g-f‖≤e) (guard : Bool) : Encloses A z U (X.enlarge e guard) g := by
  obtain ⟨F,G,hv,hf⟩ := he
  refine ⟨F,G,⟨hv.val,hv.lin⟩,?_⟩
  change _≤((X.err+e:ℕ):ℝ)
  rw [Nat.cast_add,show (A.unit:ℂ)*g-model A F G z U=(A.unit*f-model A F G z U)+A.unit*(g-f)
    by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_natCast]
  exact add_le_add hf h

def Grid.poly (A : Grid) (X : Jet) (q : ℕ) : ℕ → Jet
  | 0 => A.nat 0
  | n+1 => A.sub (A.rat 1 (2*q+1)) (A.mul X (A.poly X (q+1) n))
def Grid.ret (A : Grid) (X : Jet) (n : ℕ) :=
  2*(A.total X)^n*A.unit/(A.unit^n)+1
def Grid.phi (A : Grid) (X : Jet) (q n : ℕ) :=
  (A.poly X q n).enlarge (A.ret X n) (X.ok && decide (2*A.total X≤A.unit))

lemma Correct.poly (S : A.Small) (hd : Domain A z U)
    (hx : Correct A z U X f) (q n : ℕ) : Correct A z U (A.poly X q n) (series f q n) := by
  induction n generalizing q with
  | zero => simpa only [Grid.poly,series,Nat.cast_zero] using S.nat (z:=z) (U:=U) 0
  | succ n ih =>
    rw [Grid.poly,series]
    have hr : Correct A z U (A.rat 1 (2*q+1)) (1/(↑(2*q+1:ℕ):ℂ)) := by
      simpa only [Nat.cast_one] using S.rat (z:=z) (U:=U) 1 (2*q+1)
    exact hr.sub (Correct.mul S hd hx (ih (q+1)))

lemma Encloses.small (H : Encloses A z U X f) (hd : Domain A z U)
    (h : 2*A.total X≤A.unit) : ‖f‖≤1/2 := by
  have hp : 2*(A.total X:ℝ)≤A.unit := by exact_mod_cast h
  exact le_of_mul_le_mul_left (by linarith [H.bound hd]) A.up_real

lemma Encloses.tail (H : Encloses A z U X f) (hd : Domain A z U)
    (h : 2*A.total X≤A.unit) (q n : ℕ) :
    (A.unit:ℝ)*‖phi q f-series f q n‖≤A.ret X n := by
  apply (mul_le_mul_of_nonneg_left (phi_error q n (H.small hd h)) A.up_real.le).trans
  have hb : (2:ℝ)*A.total X^n*A.unit≤(A.ret X n:ℝ)*A.unit^n := by
    exact_mod_cast cast_upper (2*A.total X^n*A.unit) (A.unit^n) (pow_pos A.up _)
  apply le_of_mul_le_mul_right _ (pow_pos A.up_real n)
  apply le_trans _ hb
  rw [show (A.unit:ℝ)*(2*‖f‖^n)*A.unit^n=2*(A.unit*‖f‖)^n*A.unit by rw [mul_pow];ring]
  gcongr
  exact H.bound hd

lemma Correct.phi (S : A.Small) (hd : Domain A z U) (hx : Correct A z U X f)
    (q n : ℕ) : Correct A z U (A.phi X q n) (phi q f) := by
  intro h
  simp only [Grid.phi,Jet.enlarge,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (hx.poly S hd q n h.1).enlarge ((hx h.2.1).tail hd h.2.2 q n) _

end PL01.Family.TwoQuery.Slate
