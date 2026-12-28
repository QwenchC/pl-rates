import Family.NearestRule
/-! A calculus lemma for lower bounds on both deviations from the end tangents. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]


namespace Choice

/-- A parametrized graph with strictly increasing first coordinate. -/
structure Bow (T B : ℝ) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  v : ℝ → ℝ
  ratio : ℝ → ℝ
  xpos : 0 < T
  slope : 0 < B
  cx : ContinuousOn x (Icc 0 T)
  cy : ContinuousOn y (Icc 0 T)
  cr : ContinuousOn ratio (Icc 0 T)
  vx : ∀ t ∈ Ioo 0 T, 0 < v t
  xd : ∀ t ∈ Ioo 0 T, HasDerivAt x (v t) t
  yd : ∀ t ∈ Ioo 0 T, HasDerivAt y (v t*ratio t) t
  rd : ∀ t ∈ Ioo 0 T, ∃ q ≥ B*v t, HasDerivAt ratio q t

namespace Bow
variable {T B s t : ℝ} (R : Bow T B)

lemma xmono : StrictMonoOn R.x (Icc 0 T) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) R.cx ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(R.xd t ht).deriv]
  exact R.vx t ht

lemma twist : MonotoneOn (fun u => R.ratio u-B*R.x u) (Icc 0 T) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (R.cr.sub (continuousOn_const.mul R.cx)) ?_ ?_
  · intro u hu
    rw [interior_Icc] at hu
    obtain ⟨q,_,hq⟩ := R.rd u hu
    exact (hq.sub ((R.xd u hu).const_mul B)).differentiableAt.differentiableWithinAt
  intro u hu
  rw [interior_Icc] at hu
  obtain ⟨q,hb,hq⟩ := R.rd u hu
  change 0 ≤ deriv (R.ratio - fun t => B*R.x t) u
  rw [(hq.sub ((R.xd u hu).const_mul B)).deriv]
  exact sub_nonneg.mpr hb

lemma parabola (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) :
    R.ratio s*(R.x t-R.x s)+B/2*(R.x t-R.x s)^2 ≤ R.y t-R.y s := by
  let f := fun u => R.y u-R.ratio s*(R.x u-R.x s)-B/2*(R.x u-R.x s)^2
  let f' := fun u => R.v u*((R.ratio u-B*R.x u)-(R.ratio s-B*R.x s))
  have hf : ContinuousOn f (Icc 0 T) := by
    have hc := R.cx
    have hd := R.cy
    unfold f
    fun_prop
  have hd (u : ℝ) (hu : u ∈ Ioo 0 T) : HasDerivAt f (f' u) u := by
    have hx := (R.xd u hu).sub_const (R.x s)
    convert ((R.yd u hu).sub (hx.const_mul (R.ratio s))).sub
      ((hx.pow 2).const_mul (B/2)) using 1 <;> try rfl
    simp only [f',Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  suffices h : f s ≤ f t by
    unfold f at h
    linarith only [h]
  rcases lt_trichotomy s t with h|h|h
  · obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f f' h
      (hf.mono (Icc_subset_Icc hs.1 ht.2))
      (fun v hv => hd _ (Ioo_subset_Ioo hs.1 ht.2 hv))
    have hu' : u ∈ Ioo 0 T := Ioo_subset_Ioo hs.1 ht.2 hu
    rw [eq_div_iff (sub_pos.mpr h).ne'] at he
    rw [← sub_nonneg,← he]
    exact mul_nonneg (mul_nonneg (R.vx u hu').le (sub_nonneg.mpr
      (R.twist hs (Ioo_subset_Icc_self hu') hu.1.le))) (sub_nonneg.mpr h.le)
  · rw [h]
  · obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f f' h
      (hf.mono (Icc_subset_Icc ht.1 hs.2))
      (fun v hv => hd _ (Ioo_subset_Ioo ht.1 hs.2 hv))
    have hu' : u ∈ Ioo 0 T := Ioo_subset_Ioo ht.1 hs.2 hu
    rw [eq_div_iff (sub_pos.mpr h).ne'] at he
    rw [← sub_nonpos,← he]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (R.vx u hu').le
      (sub_nonpos.mpr (R.twist (Ioo_subset_Icc_self hu') hs hu.2.le))) (sub_nonneg.mpr h.le)

lemma support (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) :
    R.ratio s*(R.x t-R.x s) ≤ R.y t-R.y s :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (half_pos R.slope).le (sq_nonneg _)))
    (R.parabola hs ht)

lemma secant (hs : s ∈ Icc (0:ℝ) T) {c : ℝ}
    (hc : R.y T-R.y 0=c*(R.x T-R.x 0)) :
    R.y s-R.y 0 ≤ c*(R.x s-R.x 0) := by
  have h0 := left_mem_Icc.mpr R.xpos.le
  have h1 := right_mem_Icc.mpr R.xpos.le
  rcases le_total (R.ratio s) c with h|h
  · linarith only [R.support hs h0,
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (R.xmono.monotoneOn h0 hs hs.1))]
  · linarith only [R.support hs h1,hc,
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (R.xmono.monotoneOn hs h1 hs.2))]

end Bow

lemma speedRatio {A M R B v : ℝ} (ha : 0 < A) (hm : 0 < M) (hr : 0 < R)
    (hb : R ≤ B) (hv : 0 < v) (ht : v ≤ 1/M) :
    A*M^3/B*v ≤ A/R/v^2 := by
  have hb' := hr.trans_le hb
  have h1 := (le_div_iff₀ hm).mp ht
  have h2 := pow_le_pow_left₀ (mul_pos hv hm).le h1 3
  rw [mul_pow,one_pow] at h2
  field_simp
  linarith only [hb,mul_le_mul_of_nonneg_left h2 hr.le]

#print axioms Bow.parabola
end Choice
end PL01.Family
