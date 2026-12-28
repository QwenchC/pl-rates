import Papers.FlowWeight
/-! An explicit supersolution of the grid inequality. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Flow
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {a m t s u v r b x y : ℝ} {F : Smooth E} {S : Set (Site E)}
variable {P Q : ℕ → E × ℝ} {i j n : ℕ}
variable {K : Set (E × ℝ)} {U V Z W : E × ℝ}
omit [CompleteSpace E]


def scatter (t s i j : ℝ) := (i*t-j*s)^2+i*t^2+j*s^2

def major (t s b i j : ℝ) :=
  exp (4*joint t s*(i+j)) * (4*b^2) * scatter t s i j

lemma harmonic (t s b x y : ℝ) :
    exp (4*joint t s)*(s*major t s b x (y+1)+t*major t s b (x+1) y)=
    (s+t)*major t s b (x+1) (y+1) := by
  have hi : s*scatter t s x (y+1)+t*scatter t s (x+1) y=
      (s+t)*scatter t s (x+1) (y+1) := by unfold scatter;ring
  let w := 4*joint t s
  have he : exp (w*(x+1+(y+1)))=exp w * exp (w*(x+(y+1))) := by
    rw [← Real.exp_add];congr 1;ring
  unfold major
  rw [show x+1+y=x+(y+1) by ring,he]
  change exp w * (s*(exp (w*_)*_*_)+t*(exp (w*_)*_*_))=(s+t)*(exp w * exp (w*_)*_*_)
  linear_combination exp w*exp (w*(x+(y+1)))*(4*b^2)*hi

lemma major_edge (ht : 0 < t) (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : r^2 ≤ 2*(x*t-y*s)*b ∨ r^2 ≤ 2*(y*s-x*t)*b) : r^4 ≤ major t s b x y := by
  have hw := joint_pos ht hs
  have hu : 1 ≤ exp (4*joint t s*(x+y)) := Real.one_le_exp_iff.mpr (by positivity)
  unfold major
  rw [mul_assoc]
  apply le_trans _ (le_mul_of_one_le_left _ hu)
  · unfold scatter
    rcases h with h|h <;> linarith only [pow_le_pow_left₀ (sq_nonneg _) h 2,
      show 0 ≤ b^2*(x*t^2+y*s^2) by positivity]
  unfold scatter; positivity

lemma Process.dissipate (H : Process a m t K P) (j : ℕ) :
    ‖(P (j+1)).1-(P j).1‖^2 ≤ 2*t*(energy m (P j)-energy m (P (j+1))) := by
  have h := H.step j
  unfold Next at h
  have he := mul_le_mul_of_nonneg_right (factor_lt H.ha H.hm H.ht H.ht').le (H.nn j)
  apply (div_le_iff₀' (mul_pos two_pos H.ht)).mp
  linarith only [h,he]

lemma Process.loss (H : Process a m t K P) (j : ℕ) :
    0 ≤ energy m (P 0)-energy m (P j) ∧
    ‖(P j).1-(P 0).1‖^2 ≤ 2*(j*t)*(energy m (P 0)-energy m (P j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ht := H.ht
    have hh := H.dissipate j
    have hn := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hh) (mul_pos two_pos ht)
    refine ⟨by linarith [ih.1],?_⟩
    push_cast
    set u := ‖(P (j+1)).1-(P j).1‖
    set v := ‖(P j).1-(P 0).1‖
    set q := 2*t*(energy m (P 0)-energy m (P j))
    have hq : 0 ≤ q := mul_nonneg (mul_pos two_pos ht).le ih.1
    have hv : v^2 ≤ j*q := by unfold q;linarith [ih.2]
    have hm : 2*u*v ≤ j*u^2+q := by
      rcases j with _|k
      · simp only [sub_self,norm_zero,mul_zero,Nat.cast_zero,zero_mul,zero_add,v]; exact hq
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(k+1) by positivity)
      linarith only [hv,sq_nonneg ((↑(k+1):ℝ)*u-v)]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ (P j).1 _) 2).trans
    change (u+v)^2 ≤ _
    unfold q at hv hm
    linarith only [hv,hm,hh,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg j : (0:ℝ) ≤ j)]

end PL01.Family.Interp.Flow
