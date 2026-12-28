import Papers.BerylRoot
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}

structure Window where
  low : ℚ
  high : ℚ

namespace Window
def holds (A : Window) (x : ℝ) := (A.low:ℝ)≤x ∧ x≤(A.high:ℝ)
def exactAt (w : ℕ → Window) (x : ℝ) :=
  Tendsto (fun i => ((w i).low:ℝ)) net (𝓝 x) ∧ Tendsto (fun i => ((w i).high:ℝ)) net (𝓝 x)
def add (A B : Window) := Window.mk (A.low+B.low) (A.high+B.high)
def sub (A B : Window) := Window.mk (A.low-B.high) (A.high-B.low)
def mul (A B : Window) : Window :=
  ⟨min (min (A.low*B.low) (A.low*B.high)) (min (A.high*B.low) (A.high*B.high)),
   max (max (A.low*B.low) (A.low*B.high)) (max (A.high*B.low) (A.high*B.high))⟩
def bot (A B : Window) := Window.mk (min A.low B.low) (min A.high B.high)
def top (A B : Window) := Window.mk (max A.low B.low) (max A.high B.high)
def root (A : Window) (n : ℕ) := Window.mk (approx n A.low) (approx n A.high+step n)

variable {A B : Window}
lemma holds.add (h : A.holds x) (k : B.holds y) : (A.add B).holds (x+y) := by
  simpa [Window.add,holds] using And.intro (add_le_add h.1 k.1) (add_le_add h.2 k.2)
lemma holds.sub (h : A.holds x) (k : B.holds y) : (A.sub B).holds (x-y) := by
  simpa [Window.sub,holds] using And.intro (sub_le_sub h.1 k.2) (sub_le_sub h.2 k.1)
lemma holds.bot (h : A.holds x) (k : B.holds y) : (A.bot B).holds (min x y) := by
  simpa [Window.bot,holds] using And.intro (min_le_min h.1 k.1) (min_le_min h.2 k.2)
lemma holds.top (h : A.holds x) (k : B.holds y) : (A.top B).holds (max x y) := by
  simpa [Window.top,holds] using And.intro (max_le_max h.1 k.1) (max_le_max h.2 k.2)

lemma lower {l r s t : ℝ} (h : l≤x ∧ x≤r) (k : s≤y ∧ y≤ t) :
    min (min (l*s) (l*t)) (min (r*s) (r*t))≤x*y := by
  have he (u : ℝ) : min (u*s) (u*t)≤u*y := by
    rcases le_total 0 u with hu|hu
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left k.1 hu)
    exact min_le_of_right_le (mul_le_mul_of_nonpos_left k.2 hu)
  rcases le_total 0 y with hy|hy
  · exact min_le_of_left_le ((he _).trans (mul_le_mul_of_nonneg_right h.1 hy))
  exact min_le_of_right_le ((he _).trans (mul_le_mul_of_nonpos_right h.2 hy))

lemma holds.mul (h : A.holds x) (k : B.holds y) : (A.mul B).holds (x*y) := by
  simp only [Window.mul,holds]
  push_cast
  refine ⟨lower h k,?_⟩
  have e := lower (x:=-x) ⟨neg_le_neg h.2,neg_le_neg h.1⟩ k
  simp only [neg_mul,min_neg_neg,neg_le_neg_iff] at e
  rwa [max_comm]
lemma holds.root (h : A.holds x) (n : ℕ) : (A.root n).holds √x := by
  simp only [Window.root,holds,Rat.cast_add]
  exact ⟨(approx_root n _).1.trans (sqrt_le_sqrt h.1),
    (sqrt_le_sqrt h.2).trans (approx_root n _).2⟩
end Window

end PL01.Family.Coin.Noise.Compute
