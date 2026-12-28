import Papers.OrbitModes
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
variable {S F : ℝ → ℝ}

lemma increase {u : ℝ → ℝ} (hab : a≤b) (hc : ContinuousOn u (Icc a b))
    (hd : ∀ t∈Ioo a b, ∃ d, HasDerivAt u d t ∧ 0≤d) : u a≤u b := by
  have h : DifferentiableOn ℝ u (interior (Icc a b)) := by
    rw [interior_Icc]
    intro t ht
    obtain ⟨_,h,_⟩ := hd _ ht
    exact h.differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc h _ (left_mem_Icc.mpr hab)
    (right_mem_Icc.mpr hab) hab
  rw [interior_Icc]
  intro t ht
  obtain ⟨_,h,d⟩ := hd t ht
  rwa [h.deriv]

lemma compare_derivs {f' g' : ℝ → ℝ} (hab : a≤b)
    (hf : ∀ t∈Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t∈Icc a b, HasDerivAt g (g' t) t)
    (hd : ∀ t∈Icc a b, f' t≤g' t) : f b-f a≤g b-g a := by
  have h := increase (u:=fun t => g t-f t) hab
    (fun t e => ((hg t e).sub (hf t e)).continuousAt.continuousWithinAt)
    (fun t e => ⟨_,(hg t (Ioo_subset_Icc_self e)).sub (hf t (Ioo_subset_Icc_self e)),
      sub_nonneg.mpr (hd t (Ioo_subset_Icc_self e))⟩)
  linarith

namespace Orbit
variable (U : Orbit p ℓ z S F)
include U

lemma high (ha : a∈Icc (-z) z) (hb : b∈Icc (-z) z) (hab : a≤b) :
    W a*S a≤W b*S b ∧ V ℓ a*F a≤V ℓ b*F b ∧ P ℓ S F a≤P ℓ S F b := by
  have hc := Icc_subset_Icc ha.1 hb.2
  have hi (t) (ht : t∈Icc a b) := U.inside_arc (hc ht)
  have hh (t) (ht : t∈Ioo a b) := U.inside_arc (hc (Ioo_subset_Icc_self ht))
  have hn (t) (ht : t∈Ioo a b) := U.nn t (hc (Ioo_subset_Icc_self ht))
  refine ⟨increase (u:=fun t => W t*S t) hab
    (fun _ e => (U.wsd (hi _ e)).continuousAt.continuousWithinAt) ?_,
    increase (u:=fun t => V ℓ t*F t) hab
    (fun _ e => (U.vfd (hi _ e)).continuousAt.continuousWithinAt) ?_,
    increase hab (fun _ e => (U.dP (hi _ e)).continuousAt.continuousWithinAt) ?_⟩
  · intro t e
    exact ⟨_,U.wsd (hh _ e),div_nonneg (mul_nonneg (wp (hh t e)).le (hn _ e).2)
      (npos U.lt (hh _ e)).le⟩
  · intro t e
    exact ⟨_,U.vfd (hh _ e),div_nonneg (mul_nonneg (mul_pos U.hp (vp U.lt (hh t e))).le
      (hn _ e).1) (wpos (hh _ e)).le⟩
  intro t e
  exact ⟨_,U.dP (hh _ e),div_nonneg (mul_nonneg (sub_nonneg.mpr U.gap.le)
    (hn _ e).1) (wpos (hh _ e)).le⟩

lemma reflect (h : t∈Icc (0:ℝ) z) : S (-t)≤S t ∧ F (-t)≤F t := by
  obtain ⟨a,b,_⟩ := U.high (a:=-t) (b:=t) ⟨neg_le_neg h.2,by linarith [h.1,h.2]⟩
    ⟨by linarith [h.1,h.2],h.2⟩ (by linarith [h.1])
  rw [w_even] at a
  rw [v_even] at b
  have ht : |t|<1 := (abs_of_nonneg h.1).trans_lt (h.2.trans_lt U.ht)
  exact ⟨le_of_mul_le_mul_left a (wp ht),le_of_mul_le_mul_left b (vp U.lt ht)⟩

lemma end_P (h : t∈Icc (-z) z) : P ℓ S F (-z)≤P ℓ S F t :=
  (U.high ⟨le_rfl,by linarith [U.hz]⟩ h h.1).2.2

lemma end_Q : Q S F (-z)≤Q S F z := by
  have hh (t) (h : t∈Icc 0 z) : |t|<1 :=
    (abs_of_nonneg h.1).trans_lt (h.2.trans_lt U.ht)
  let A (t : ℝ) := Q S F t-Q S F (-t)
  have hd (t) (h : t∈Icc 0 z) :=
    (U.dQ (hh _ h)).sub ((U.dQ (t:=-t) (by simpa using hh t h)).comp t (hasDerivAt_neg t))
  have l : A 0≤A z := by
    refine increase U.hz.le (fun _ e => (hd _ e).continuousAt.continuousWithinAt) ?_
    intro t ht
    have h := Ioo_subset_Icc_self ht
    refine ⟨_,hd t h,?_⟩
    have hw := wpos (hh _ h)
    have he : w (-t)=w t := by simp [w]
    rw [he]
    have h1 := mul_nonneg (mul_pos (sub_pos.mpr U.hu) ht.1).le
      (sub_nonneg.mpr (U.reflect h).1)
    field_simp
    linarith
  simpa [A] using l
end Orbit
end PL01.Family.PG.Transfer
