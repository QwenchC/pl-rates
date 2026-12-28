import Papers.OrbitOrder
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
variable {S F : ℝ → ℝ}
namespace Orbit
variable (U : Orbit p ℓ z S F)
include U
lemma end_T : P p S F z≤P p S F (-z) := by
  have hh (t) (h : t∈Icc 0 z) : |t|<1 :=
    (abs_of_nonneg h.1).trans_lt (h.2.trans_lt U.ht)
  let A (t : ℝ) := P p S F (-t)-P p S F t
  have hd (t) (h : t∈Icc 0 z) :=
    ((U.dT (t:=-t) (by simpa using hh t h)).comp t (hasDerivAt_neg t)).sub (U.dT (hh _ h))
  have l : A 0≤A z := by
    refine increase U.hz.le (fun _ e => (hd _ e).continuousAt.continuousWithinAt) ?_
    intro t ht
    have h := Ioo_subset_Icc_self ht
    refine ⟨_,hd t h,?_⟩
    have hw := npos U.lt (hh _ h)
    have he : n ℓ (-t)=n ℓ t := by simp [n]
    rw [he]
    have h1 := mul_nonneg (mul_pos (sub_pos.mpr U.gap) ht.1).le
      (sub_nonneg.mpr (U.reflect h).2)
    field_simp
    linarith
  simpa [A] using l

lemma maxQ (h : t∈Icc (-z) z) : Q S F t≤Q S F z := by
  have hh (t) (e : t∈Icc (-z) z) := U.dQ (U.inside_arc e)
  have hp := sub_pos.mpr U.hu
  rcases le_total 0 t with he|he
  · have ss : Icc t z ⊆ Icc (-z) z := Icc_subset_Icc_left h.1
    apply increase h.2 (fun s hs => (hh _ (ss hs)).continuousAt.continuousWithinAt)
    intro s e
    have hi := ss (Ioo_subset_Icc_self e)
    exact ⟨_,hh _ hi,div_nonneg (mul_nonneg (mul_pos hp (he.trans_lt e.1)).le (U.nn _ hi).1)
      (wpos (U.inside_arc hi)).le⟩
  have ss : Icc (-z) t ⊆ Icc (-z) z := Icc_subset_Icc_right h.2
  apply le_trans _ U.end_Q
  apply neg_le_neg_iff.mp
  apply increase (u:=fun v => -Q S F v) h.1 (fun _ hs => (hh _ (ss hs)).neg.continuousAt.continuousWithinAt)
  intro s e
  have hi := ss (Ioo_subset_Icc_self e)
  exact ⟨_,(hh _ hi).neg,neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp.le (e.2.le.trans he))
      (U.nn _ hi).1) (wpos (U.inside_arc hi)).le)⟩

omit U in
lemma gamma_min (hl : ℓ<1) (hu : z<1) (h : t∈Icc (-z) z) : gamma ℓ z≤gamma ℓ t := by
  have ht : |t|<1 := (abs_le.mpr h).trans_lt hu
  have hz : |z|<1 := (abs_of_nonneg ((abs_nonneg t).trans (abs_le.mpr h))).trans_lt hu
  rw [gamma,gamma,div_le_div_iff₀ (vp hl hz) (vp hl ht)]
  apply le_of_sq_le_sq _ (mul_pos (wp ht) (vp hl hz)).le
  rw [mul_pow,mul_pow,ws ht,ws hz,vs hl ht,vs hl hz]
  linarith [mul_nonneg (sub_nonneg.mpr hl.le)
    (sub_nonneg.mpr (show t^2≤z^2 by nlinarith [h.1,h.2]))]
end Orbit
end PL01.Family.PG.Transfer
