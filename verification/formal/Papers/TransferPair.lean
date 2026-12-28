import Papers.ODESpan
/-! Paper IV §§2 and 4. Solve the diagonally rescaled two-dimensional linear system. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}

structure Domain (p ℓ : ℝ) : Prop where
  hp : 0<p
  hu : p<1
  hl : -1≤ℓ
  gap : ℓ<p

lemma Domain.lt (P : Domain p ℓ) : ℓ<1 := P.gap.trans P.hu
def w (t : ℝ) := 1-t^2
def n (ℓ t : ℝ) := 1-ℓ*t^2
def W (t : ℝ) := √(w t)
def V (ℓ t : ℝ) := √(n ℓ t)
def B (ℓ t : ℝ) := W t/(V ℓ t)^3
def C (ℓ t : ℝ) := V ℓ t/(W t)^3

lemma wpos (h : |t|<1) : 0<w t := by
  unfold w
  nlinarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
lemma npos (hl : ℓ<1) (h : |t|<1) : 0<n ℓ t := by
  unfold n
  have ht := wpos h
  unfold w at ht
  nlinarith [mul_le_of_le_one_left (sq_nonneg t) hl.le]
lemma wp (h : |t|<1) : 0<W t := sqrt_pos.mpr (wpos h)
lemma vp (hl : ℓ<1) (h : |t|<1) : 0<V ℓ t := sqrt_pos.mpr (npos hl h)
lemma ws (h : |t|<1) : W t^2=1-t^2 := sq_sqrt (wpos h).le
lemma vs (hl : ℓ<1) (h : |t|<1) : V ℓ t^2=1-ℓ*t^2 := sq_sqrt (npos hl h).le
lemma bp (hl : ℓ<1) (h : |t|<1) : 0<B ℓ t := div_pos (wp h) (pow_pos (vp hl h) _)
lemma cp (hl : ℓ<1) (h : |t|<1) : 0<C ℓ t := div_pos (vp hl h) (pow_pos (wp h) _)

def rhs (f g : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) := (f t*z.2,g t*z.1)

lemma span_bound (hf : ∀ t : ℝ, |t|<1 → ContinuousAt f t)
    (hg : ∀ t : ℝ, |t|<1 → ContinuousAt g t) : ODESpan.spanBound (rhs f g) := by
  intro r hr
  have hi (t : ℝ) (ht : t∈Icc (-r) r) : |t|<1 := (abs_le.mpr ht).trans_lt hr.2
  have hc : ContinuousOn f (Icc (-r) r) := fun t e => (hf t (hi _ e)).continuousWithinAt
  have hd : ContinuousOn g (Icc (-r) r) := fun t e => (hg t (hi _ e)).continuousWithinAt
  obtain ⟨L,hL⟩ := isCompact_Icc.bddAbove_image (hc.norm.add hd.norm)
  have hl (t : ℝ) (ht : t∈Icc (-r) r) :
      ‖f t‖ ≤ max L 0 ∧ ‖g t‖ ≤ max L 0 :=
    by
      have h : ‖f t‖+‖g t‖ ≤ max L 0 := (hL (mem_image_of_mem _ ht)).trans (le_max_left _ _)
      constructor <;> linarith [norm_nonneg (f t),norm_nonneg (g t)]
  refine ⟨⟨max L 0,le_max_right _ _⟩,fun _ _ => by simp [rhs],
    fun _ => (hc.mul continuousOn_const).prodMk (hd.mul continuousOn_const),?_⟩
  intro t ht
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [rhs,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,← mul_sub,norm_mul]
  exact max_le (mul_le_mul (hl _ ht).1 (le_max_right _ _) (norm_nonneg _) (le_max_right _ _))
    (mul_le_mul (hl _ ht).2 (le_max_left _ _) (norm_nonneg _) (le_max_right _ _))

structure Run (p ℓ : ℝ) (X Y : ℝ → ℝ) : Prop where
  dx : ∀ t : ℝ, |t|<1 → HasDerivAt X (B ℓ t*Y t) t
  dy : ∀ t : ℝ, |t|<1 → HasDerivAt Y (p*C ℓ t*X t) t

lemma bounded (p : ℝ) (hl : ℓ<1) :
    ODESpan.spanBound (rhs (B ℓ) (fun t => p*C ℓ t)) := by
  apply span_bound
  · intro t ht
    have := vp hl ht
    unfold B
    exact ContinuousAt.div (by unfold W w;fun_prop) (by unfold V n;fun_prop) (by positivity)
  intro t ht
  apply continuousAt_const.mul
  have := wp ht
  unfold C
  exact ContinuousAt.div (by unfold V n;fun_prop) (by unfold W w;fun_prop) (by positivity)

theorem solution (p : ℝ) (hl : ℓ<1) (x y : ℝ) :
    ∃ X Y, X 0=x ∧ Y 0=y ∧ Run p ℓ X Y := by
  obtain ⟨Z,hz,hd⟩ := (bounded p hl).solution (x,y)
  exact ⟨fun t => (Z t).1,fun t => (Z t).2,congrArg Prod.fst hz,congrArg Prod.snd hz,
    fun t h => (hd t h).fst,fun t h => (hd t h).snd⟩
end PL01.Family.PG.Transfer
