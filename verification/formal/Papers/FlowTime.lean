import Papers.FlowStep
/-! The first crossing of a positive radius occurs at a uniformly bounded time. -/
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

def rate (a : ℝ) := a/(2*(1+a))
lemma rate_pos (ha : 0 < a) : 0 < rate a := by unfold rate;positivity

lemma drop_rate (ha : 0 < a) (hm : m ≤ 1/2) (ht : 0 < t) (ht' : t < 1) :
    factor a m t*(1+rate a*t) ≤ 1 := by
  have hp := den_pos ha hm ht ht'
  rw [factor,div_mul_eq_mul_div,div_le_iff₀ hp,one_mul,denominator]
  have hr : (1+a*t)*rate a ≤ a/2 := by
    unfold rate;field_simp;nlinarith
  have hh : m*t ≤ 1/2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hr ht.le,
    mul_le_mul_of_nonneg_left hh (mul_pos ha ht).le]

namespace Descent
variable (H : Descent a m t P)
include H
omit [InnerProductSpace ℝ E]

lemma shrink (i : ℕ) :
    energy m (P (i+1))*(1+rate a*t) ≤ energy m (P i) := by
  have hh := H.step i
  have ht := H.ht;have hr := rate_pos H.ha
  unfold Next at hh
  apply (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans hh)
    (by positivity : 0 ≤ 1+rate a*t)).trans
  linarith only [mul_le_mul_of_nonneg_right (drop_rate H.ha H.hm H.ht H.ht') (H.nn i)]

lemma linear_rate (i : ℕ) :
    energy m (P i)*(1+i*t*rate a) ≤ energy m (P 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ht := H.ht;have hr := rate_pos H.ha
    have h := H.shrink i
    have hn : energy m (P (i+1)) ≤ energy m (P i) :=
      (le_mul_of_one_le_right (H.nn _) (by nlinarith : 1 ≤ 1+rate a*t)).trans h
    push_cast
    linarith only [h,ih,mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ i*t*rate a)]

lemma clock (hu : 0 < u) : ↑(H.cut u)*t ≤ 1/(u^2*rate a)+1 := by
  have ha := H.ha;have hr := rate_pos ha;have ht := H.ht
  generalize he : H.cut u=j
  cases j with
  | zero => simp only [Nat.cast_zero,zero_mul];positivity
  | succ i =>
    have hi : u*rad a m (P 0) < rad a m (P i) := by
      by_contra! h
      have h' := H.minimal hu.le (h.trans (le_add_of_nonneg_right ht.le))
      omega
    have hb : u^2*energy m (P 0) < energy m (P i) := by
      rw [rad_energy ha (H.nn 0),rad_energy ha (H.nn i)]
      have hh := pow_lt_pow_left₀ hi (mul_nonneg hu.le (rad_nn _ _ _)) (by decide : 2≠0)
      linarith only [mul_lt_mul_of_pos_left hh ha]
    have hq : i*t*(u^2*rate a) ≤ 1 := by
      have hp := mul_lt_mul_of_pos_right hb (by positivity : 0 < 1+i*t*rate a)
      have hn : 0 < energy m (P 0) := lt_of_le_of_lt
        (mul_nonneg (mul_nonneg (sq_nonneg _) (H.nn _)) (by positivity)) (hp.trans_le (H.linear_rate i))
      apply le_of_mul_le_mul_left _ hn
      linarith only [hp,H.linear_rate i,mul_nonneg (sq_nonneg u) hn.le]
    have hh := (le_div_iff₀ (by positivity : 0 < u^2*rate a)).mpr hq
    push_cast;linarith [H.ht']

end Descent

end PL01.Family.Interp.Flow
