import Family.IPRough
/-! Descent cost controls length in the square root of the height. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

variable {a m : ℝ} {S : Set (Site E)} {K : Set (E × ℝ)} {F : Smooth E}
variable {ι : Type*} {d : ι → Site E} {X : ι → ℝ → E}

def rad (a m : ℝ) (v : E × ℝ) := √(2*energy m v/a)

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma rad_nn (a m : ℝ) (v : E × ℝ) : 0 ≤ rad a m v := sqrt_nonneg _

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma rad_energy {v : E × ℝ} (ha : 0 < a) (he : 0 ≤ energy m v) :
    energy m v = a*(rad a m v)^2/2 := by
  rw [rad,sq_sqrt (by positivity)]
  field_simp

variable {t : ℝ}

lemma factor_speed (ha : 0 < a) (hm : m ≤ 0)
    (ht : 0 < t) (ht' : t < 1) :
    a*t*factor a m t ≤ (1+a*t)^2*(1-factor a m t) := by
  have hpos := den_pos ha (show m ≤ 1/2 by linarith) ht ht'
  have h1 : a*t*factor a m t ≤ (1+a*t)*(1-factor a m t) := by
    unfold factor
    field_simp
    unfold denominator
    linarith only [mul_nonpos_of_nonpos_of_nonneg hm
      (show 0 ≤ a*t^2 by positivity)]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr
    (factor_lt ha (by linarith) ht ht').le))
  nlinarith [show 0 ≤ a*t by positivity]

lemma travel_step {R D l : ℝ} (ha : 0 < a) (hm : m ≤ 0) (ht : 0 < t)
    (ht' : t < 1) (hR : 0 ≤ R)
    (h : l^2 ≤ a*t*(factor a m t*R^2-D^2)) :
    D ≤ R ∧ l ≤ (1+a*t)*(R-D) ∧ l ≤ √(a*t)*R := by
  let b := factor a m t
  have hb : b < 1 := factor_lt ha (by linarith) ht ht'
  have h1 : D^2 ≤ b*R^2 := sub_nonneg.mp
    (nonneg_of_mul_nonneg_right ((sq_nonneg l).trans h) (mul_pos ha ht))
  have h2 : b*R^2 ≤ R^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg R)]
  have h3 : D ≤ R := le_of_sq_le_sq (h1.trans h2) hR
  refine ⟨h3,?_,?_⟩
  · apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (sub_nonneg.mpr h3))
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hb)
    have h4 := mul_le_mul_of_nonneg_right (factor_speed ha hm ht ht') (sq_nonneg (R-D))
    change l^2 ≤ a*t*(b*R^2-D^2) at h
    change a*t*b*(R-D)^2 ≤ (1+a*t)^2*(1-b)*(R-D)^2 at h4
    linarith only [h4, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hb.le),
      mul_nonneg (mul_pos ha ht).le (sq_nonneg (D-b*R))]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sub_le_self _ (sq_nonneg _)).trans h2

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma Next.travel {u v : E × ℝ} (ha : 0 < a) (hm : m ≤ 0)
    (ht : 0 < t) (ht' : t < 1) (hu : 0 ≤ energy m u) (hv : 0 ≤ energy m v)
    (hn : Next a m t u v) :
    rad a m v ≤ rad a m u ∧
    ‖v.1-u.1‖ ≤ (1+a*t)*(rad a m u-rad a m v) ∧
    ‖v.1-u.1‖ ≤ √(a*t)*rad a m u := by
  apply travel_step ha hm ht ht' (rad_nn _ _ _)
  rw [Next,rad_energy ha hu,rad_energy ha hv] at hn
  field_simp at hn
  linarith only [hn]

structure Descent (a m t : ℝ) (P : ℕ → E × ℝ) : Prop where
  ha : 0 < a
  hm : m ≤ 0
  ht : 0 < t
  ht' : t < 1
  nn : ∀ n, 0 ≤ energy m (P n)
  step : ∀ n, Next a m t (P n) (P (n+1))

namespace Descent
variable {P : ℕ → E × ℝ} (H : Descent a m t P)
include H
omit [InnerProductSpace ℝ E] [CompleteSpace E]

lemma piece (j : ℕ) :
    rad a m (P (j+1)) ≤ rad a m (P j) ∧
    ‖(P (j+1)).1-(P j).1‖ ≤ (1+a*t)*(rad a m (P j)-rad a m (P (j+1))) ∧
    ‖(P (j+1)).1-(P j).1‖ ≤ √(a*t)*rad a m (P j) :=
  (H.step j).travel H.ha H.hm H.ht H.ht' (H.nn j) (H.nn _)

lemma length {i j : ℕ} (h : i ≤ j) :
    ‖(P j).1-(P i).1‖ ≤ (1+a*t)*(rad a m (P i)-rad a m (P j)) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P j).1 _).trans ?_
    linarith only [ih,(H.piece j).2.1]

lemma drop (n : ℕ) : energy m (P n) ≤ (factor a m t)^n * energy m (P 0) := by
  have ht := H.ht
  induction n with
  | zero => simp
  | succ n ih =>
    have h := H.step n
    unfold Next at h
    rw [pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih
      (factor_pos H.ha (H.hm.trans (by norm_num)) H.ht H.ht').le)
    exact (le_add_of_nonneg_right (by positivity)).trans h

lemma hit (u : ℝ) (hu : 0 ≤ u) :
    ∃ j : ℕ, rad a m (P j) ≤ u*rad a m (P 0)+t := by
  have ha := H.ha
  have ht := H.ht
  have hm : m ≤ 1/2 := H.hm.trans (by norm_num)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (factor_pos ha hm ht H.ht').le (factor_lt ha hm ht H.ht')).mul_const (energy m (P 0))
  rw [zero_mul] at h
  obtain ⟨j,hj⟩ := (h.eventually (gt_mem_nhds (show (0:ℝ) < a*t^2/2 by positivity))).exists
  refine ⟨j,le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hu (rad_nn _ _ _)))⟩
  apply le_of_sq_le_sq _ ht.le
  have h1 := (H.drop j).trans (le_of_lt hj)
  rw [rad_energy ha (H.nn j)] at h1
  apply le_of_mul_le_mul_left _ ha
  linarith only [h1]
end Descent
