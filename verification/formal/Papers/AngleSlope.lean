import Papers.AngleEnergy
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}

lemma strict_skipping (hab : a<b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x∈Ioo a b, x≠t → ∃ d, HasDerivAt f d x ∧ 0<d) : f a<f b := by
  by_cases ht : t∈Ioo a b
  · exact lt_trans (rise ht.1 (hc.mono (Icc_subset_Icc_right ht.2.le))
      (fun x h => hd x ⟨h.1,h.2.trans ht.2⟩ h.2.ne))
      (rise ht.2 (hc.mono (Icc_subset_Icc_left ht.1.le))
      (fun x h => hd x ⟨ht.1.trans h.1,h.2⟩ h.1.ne'))
  exact rise hab hc fun x h => hd x h (fun e => ht (e ▸ h))

lemma slope_bounds {E d : ℝ} (hp : 0<p) (hy : 0<y)
    (ha : 0<a) (hb : 0<b)
    (eq : 2*E*d=1-y) (h : a^2+b^2*y/p≤2*E) :
    -p/b^2<d ∧ d<1/a^2 := by
  have he : 0<2*E := lt_of_lt_of_le (by positivity) h
  have hl : b^2*y < 2*E*p :=
    (div_lt_iff₀ hp).mp (by linarith [sq_pos_of_pos ha])
  have hu : a^2<2*E := by linarith [show 0<b^2*y/p by positivity]
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_left _ he.le
    linarith only [hl,sq_pos_of_pos hb,congrArg (fun c : ℝ => c*b^2) eq]
  · rw [lt_div_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_left _ he.le
    linarith only [hu,show 0<y*a^2 by positivity,congrArg (fun c : ℝ => c*a^2) eq]

namespace Frame.Join
variable {L : Frame p ℓ} (j : L.Join t)
include j

lemma slopes (hx : x∈Ioo (L.rβ 0) (cut ℓ)) (hne : x≠L.rβ t) :
    ∃ d, HasDerivAt (L.L0 t) d x ∧ -p/(x-ℓ)^2<d ∧ d<1/(1-x)^2 := by
  obtain ⟨E,y,h,hy,_,hE⟩ := j.genuine hx hne
  obtain ⟨d,hd,e⟩ := h.der
  obtain ⟨h1,h2⟩ := j.range_bound (Ioo_subset_Icc_self hx)
  exact ⟨d,hd,slope_bounds L.hp hy (sub_pos.mpr h2)
    (sub_pos.mpr (max_lt_iff.mp h1).1) e hE⟩

lemma peak_deriv (hx : x∈Ioo (L.rβ 0) (cut ℓ)) (hne : x≠L.rβ t) :
    ∃ d, HasDerivAt (L.L0 t) d x ∧ (L.mark t x<1/2 → 0<d) ∧
      (1/2<L.mark t x → d<0) := by
  obtain ⟨E,y,h,hy,hm,hE⟩ := j.genuine hx hne
  obtain ⟨d,hd,e⟩ := h.der
  rw [hm,squash]
  have := L.hp
  have hb := sub_pos.mpr (j.range_bound (Ioo_subset_Icc_self hx)).2
  have h0 : 0<2*E := lt_of_lt_of_le (by positivity) hE
  refine ⟨d,hd,fun h => pos_of_mul_pos_right ?_ h0.le,fun h => neg_of_mul_neg_right ?_ h0.le⟩
  · linarith [(div_lt_iff₀ (by positivity : 0<1+y)).mp h]
  · linarith [(lt_div_iff₀ (by positivity : 0<1+y)).mp h]
end Frame.Join
end PL01.Family.PG.Transfer
