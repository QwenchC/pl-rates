import Family.IPTree
/-! Dimension-independent bounds for each fixed finite expression. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

variable {a m : ℝ} {S : Set (Site E)} {K : Set (E × ℝ)} {F : Smooth E}
variable {ι : Type*} {d : ι → Site E} {z : Req ι → E × ℝ} {N : ℕ}

def size (m r : ℝ) := r + |m|/2*r^2

def outer (a m t r : ℝ) :=
  let w := |factor a m t| * size m r
  let b := r+√(2*t*w)
  b+w+|m|/2*b^2

def bound (a m : ℝ) (C : ι → ℝ) : Req ι → ℝ
  | .start i => C i
  | .combine u v => (bound a m C u + bound a m C v)/2
  | .refine u n => outer a m (time n) (bound a m C u)

lemma bound_nn (a m : ℝ) {C : ι → ℝ} (hc : ∀ i, 0 ≤ C i) (u : Req ι) :
    0 ≤ bound a m C u := by
  induction u with
  | start i => exact hc i
  | combine u v hu hv => rw [bound];positivity
  | refine u n hu => rw [bound];unfold outer size;dsimp;positivity

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma Next.limit {t r : ℝ} {u v : E × ℝ} (h : Next a m t u v)
    (ht : 0 < t) (hb : ‖u‖ ≤ r) (hn : 0 ≤ energy m v) : ‖v‖ ≤ outer a m t r := by
  let w := |factor a m t| * size m r
  let b := r+√(2*t*w)
  have hr := (norm_nonneg u).trans hb
  have hs := (norm_fst_le u).trans hb
  have he : |energy m u| ≤ size m r := by
    unfold energy size
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [← Real.norm_eq_abs]
      exact (norm_snd_le u).trans hb
    · rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg ‖u.1‖)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2) (by positivity)
  have h1 : energy m v+‖v.1-u.1‖^2/(2*t) ≤ w := h.trans
    ((le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left he (abs_nonneg _)))
  have h2 : ‖v.1-u.1‖^2/(2*t) ≤ w := by linarith only [h1,hn]
  rw [div_le_iff₀ (by positivity),mul_comm w] at h2
  have h3 : ‖v.1‖ ≤ b := by
    have h4 := Real.le_sqrt_of_sq_le h2
    unfold b
    linarith only [h4,hs,norm_le_norm_sub_add v.1 u.1]
  have h4 : |energy m v| ≤ w := by
    rw [abs_of_nonneg hn]
    exact (le_add_of_nonneg_right (by positivity)).trans h1
  have h5 : |v.2| ≤ w+|m|/2*b^2 := by
    calc
      _ = |energy m v + m/2*‖v.1‖^2| := by rw [energy,sub_add_cancel]
      _ ≤ _ := by
        refine (abs_add_le _ _).trans (add_le_add h4 ?_)
        rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg ‖v.1‖)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2) (by positivity)
  have hw := (abs_nonneg _).trans h4
  have hbb := (norm_nonneg _).trans h3
  rw [Prod.norm_def,Real.norm_eq_abs]
  change _ ≤ b+w+|m|/2*b^2
  exact max_le (by linarith only [h3,hw,show 0 ≤ |m|/2*b^2 by positivity])
    (by linarith only [h5,hbb])

omit [CompleteSpace E] in
lemma Window.bounded (H : Window a m d z N) {C : ι → ℝ}
    (h : ∀ i, ‖(d i).lift m‖ ≤ C i) {u : Req ι} (hu : level u ≤ N) :
    ‖z u‖ ≤ bound a m C u := by
  induction u with
  | start i =>
    rw [H.root,bound]
    exact h i
  | combine u v iu iv =>
    rw [H.combine _ _ hu,half,bound]
    simp only [level,Nat.succ_le_iff] at hu
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hu.le
    linarith only [iu h₁,iv h₂]
  | refine u n ih =>
    rw [bound]
    apply (H.descend _ _ hu).limit (time_pos n) _ (H.nn _ hu)
    apply ih
    simp only [level,Nat.succ_le_iff] at hu
    exact (le_max_left _ _).trans hu.le

def trim (z : Req ι → E × ℝ) (n : ℕ) (u : Req ι) :=
  if level u ≤ n then z u else 0

omit [CompleteSpace E] in
lemma Window.trim_bound (H : Window a m d z N) {C : ι → ℝ}
    (h : ∀ i, ‖(d i).lift m‖ ≤ C i) (u : Req ι) :
    ‖trim z N u‖ ≤ bound a m C u := by
  unfold trim
  split
  · exact H.bounded h ‹_›
  · rw [norm_zero]
    exact bound_nn _ _ (fun i => (norm_nonneg _).trans (h i)) _
