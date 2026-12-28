import Family.IPCross
/-! Radius sampling for either sign of the transformed quadratic. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Flow
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {a m t s u v r b x y : ℝ} {F : Smooth E} {S : Set (Site E)}

def stretch (a t u v : ℝ) := (1+a*t)*(1+t)*(v-u)+√(a*t)+t
lemma speed (ha : 0 < a) (hm : m ≤ 1/2) (ht : 0 < t) (ht' : t < 1) :
    a*t*factor a m t ≤ ((1+a*t)*(1+t))^2*(1-factor a m t) := by
  have h1 : a*t*factor a m t ≤ ((1+a*t)*(1+t))*(1-factor a m t) := by
    have hpos := den_pos ha hm ht ht'
    have h : 1 ≤ (1+t)*(1-m*t) := by
      have h' : 0 ≤ (1+t)*t := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hm h']
    unfold factor
    field_simp
    unfold denominator
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ a*t*(1+a*t) by positivity),
      mul_le_mul_of_nonneg_left h (show 0 ≤ a*t by positivity),h]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr
    (factor_lt ha hm ht ht').le))
  have h2 : 1 ≤ (1+a*t)*(1+t) := one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
  nlinarith

lemma travel_step {R D l : ℝ} (ha : 0 < a) (hm : m ≤ 1/2) (ht : 0 < t)
    (ht' : t < 1) (hR : 0 ≤ R)
    (h : l^2 ≤ a*t*(factor a m t*R^2-D^2)) :
    D ≤ R ∧ l ≤ ((1+a*t)*(1+t))*(R-D) ∧ l ≤ √(a*t)*R := by
  let b := factor a m t
  have hb : b < 1 := factor_lt ha (by linarith) ht ht'
  have h1 : D^2 ≤ b*R^2 := sub_nonneg.mp
    (nonneg_of_mul_nonneg_right ((sq_nonneg l).trans h) (mul_pos ha ht))
  have h2 : b*R^2 ≤ R^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg R)]
  have h3 : D ≤ R := le_of_sq_le_sq (h1.trans h2) hR
  refine ⟨h3,?_,?_⟩
  · apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (sub_nonneg.mpr h3))
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hb)
    have h4 := mul_le_mul_of_nonneg_right (speed ha hm ht ht') (sq_nonneg (R-D))
    change l^2 ≤ a*t*(b*R^2-D^2) at h
    change a*t*b*(R-D)^2 ≤ ((1+a*t)*(1+t))^2*(1-b)*(R-D)^2 at h4
    linarith only [h4, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hb.le),
      mul_nonneg (mul_pos ha ht).le (sq_nonneg (D-b*R))]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sub_le_self _ (sq_nonneg _)).trans h2

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma travel {u v : E × ℝ} (ha : 0 < a) (hm : m ≤ 1/2)
    (ht : 0 < t) (ht' : t < 1) (hu : 0 ≤ energy m u) (hv : 0 ≤ energy m v)
    (hn : Next a m t u v) :
    rad a m v ≤ rad a m u ∧
    ‖v.1-u.1‖ ≤ ((1+a*t)*(1+t))*(rad a m u-rad a m v) ∧
    ‖v.1-u.1‖ ≤ √(a*t)*rad a m u := by
  apply travel_step ha hm ht ht' (rad_nn _ _ _)
  rw [Next,rad_energy ha hu,rad_energy ha hv] at hn
  field_simp at hn
  linarith only [hn]

structure Descent (a m t : ℝ) (P : ℕ → E × ℝ) : Prop where
  ha : 0 < a
  hm : m ≤ 1/2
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
    ‖(P (j+1)).1-(P j).1‖ ≤ ((1+a*t)*(1+t))*(rad a m (P j)-rad a m (P (j+1))) ∧
    ‖(P (j+1)).1-(P j).1‖ ≤ √(a*t)*rad a m (P j) :=
  travel H.ha H.hm H.ht H.ht' (H.nn j) (H.nn _) (H.step j)

lemma length {i j : ℕ} (h : i ≤ j) :
    ‖(P j).1-(P i).1‖ ≤ ((1+a*t)*(1+t))*(rad a m (P i)-rad a m (P j)) := by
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
      (factor_pos H.ha (H.hm) H.ht H.ht').le)
    exact (le_add_of_nonneg_right (by positivity)).trans h

lemma hit (u : ℝ) (hu : 0 ≤ u) :
    ∃ j : ℕ, rad a m (P j) ≤ u*rad a m (P 0)+t := by
  have ha := H.ha
  have ht := H.ht
  have hm : m ≤ 1/2 := H.hm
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
namespace Descent
variable {P : ℕ → E × ℝ} (H : Descent a m t P)
omit [InnerProductSpace ℝ E] [CompleteSpace E]

def cut (u : ℝ) := Nat.find (H.hit (max u 0) (le_max_right u 0))

lemma cut_spec {u : ℝ} (hu : 0 ≤ u) :
    rad a m (P (H.cut u)) ≤ u*rad a m (P 0)+t := by
  have h := Nat.find_spec (H.hit (max u 0) (le_max_right u 0))
  change rad a m (P (H.cut u)) ≤ max u 0*rad a m (P 0)+t at h
  rwa [max_eq_left hu] at h

lemma minimal {u : ℝ} (hu : 0 ≤ u) {j : ℕ}
    (hj : rad a m (P j) ≤ u*rad a m (P 0)+t) :
    H.cut u ≤ j := by
  apply Nat.find_min'
  rwa [max_eq_left hu]

lemma cut_one : H.cut 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply H.minimal zero_le_one
  rw [one_mul]
  exact le_add_of_nonneg_right H.ht.le

lemma cut_anti {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) : H.cut v ≤ H.cut u :=
  H.minimal (hu.trans hv) ((H.cut_spec hu).trans
    (add_le_add (mul_le_mul_of_nonneg_right hv (rad_nn _ _ _)) le_rfl))

lemma cut_travel {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    ‖(P (H.cut u)).1-(P (H.cut v)).1‖ ≤
       stretch a t u v * rad a m (P 0) := by
  have ht := H.ht
  have ha := H.ha
  have hn := rad_nn a m (P 0)
  have h0 := sub_nonneg.mpr hv
  rcases (H.cut_anti hu hv).eq_or_lt with e | e
  · rw [e,sub_self,norm_zero]
    unfold stretch
    positivity
  generalize hj : H.cut u = j at e ⊢
  cases j with
  | zero => omega
  | succ k =>
    have h1 := H.length (show H.cut v ≤ k by omega)
    have h2 : u*rad a m (P 0)+t ≤ rad a m (P k) := by
      by_contra! h
      have h3 := H.minimal hu h.le
      omega
    have h3 := H.cut_spec (hu.trans hv)
    have h4 : rad a m (P k) ≤ rad a m (P 0) := by
      clear h1 h2 hj e
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (H.piece k).1.trans ih
    have h5 := (H.piece k).2.2.trans (mul_le_mul_of_nonneg_left h4 (sqrt_nonneg _))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P k).1 _).trans ?_
    unfold stretch
    linarith only [h1,h5,mul_nonneg ht.le hn,
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1+a*t)*(1+t) by positivity),
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ (1+a*t)*(1+t) by positivity)]
end Descent

end PL01.Family.Interp.Flow
