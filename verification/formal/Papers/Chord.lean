import Papers.Slope
/-! Paper I. Chord inequalities on each arc, including the limiting right endpoint. -/
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Bend
variable {p ℓ z t x y r s : ℝ}

structure Chord (x f s y g t : ℝ) : Prop where
  lt : x < y
  left : s*(y-x) < g-f
  right : g-f < t*(y-x)

variable {f g a b c : ℝ}

lemma Chord.rise (H : Chord x f s y g t) : s < t :=
  lt_of_mul_lt_mul_right (H.left.trans H.right) (sub_nonneg.mpr H.lt.le)

lemma Chord.trans (H : Chord x f s y g t) (K : Chord y g t z a b) : Chord x f s z a b := by
  refine ⟨H.lt.trans K.lt,?_,?_⟩
  · linarith only [H.left,K.left,mul_le_mul_of_nonneg_right H.rise.le (sub_nonneg.mpr K.lt.le)]
  · linarith only [H.right,K.right,mul_le_mul_of_nonneg_right K.rise.le (sub_nonneg.mpr H.lt.le)]

lemma secant (X Y D S : ℝ → ℝ) (u : Set ℝ) (hu : Icc a b ⊆ u)
    (hab : a < b) (hX : ContinuousOn X u) (hY : ContinuousOn Y u)
    (mx : StrictMonoOn X u) (ms : StrictMonoOn S u)
    (dx : ∀ v ∈ Ioo a b, HasDerivAt X (D v) v)
    (dy : ∀ v ∈ Ioo a b, HasDerivAt Y (S v * D v) v)
    (pos : ∀ v ∈ Ioo a b, 0 < D v) :
    Chord (X a) (Y a) (S a) (X b) (Y b) (S b) := by
  obtain ⟨v,hv,h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope X D hab (hX.mono hu)
    dx Y (fun w => S w * D w) (hY.mono hu) dy
  have he : Y b-Y a = S v * (X b-X a) := by
    apply mul_right_cancel₀ (pos _ hv).ne'
    rw [h]
    ring
  have ha := hu (left_mem_Icc.mpr hab.le)
  have hb := hu (right_mem_Icc.mpr hab.le)
  have hc := hu (Ioo_subset_Icc_self hv)
  have ht := mx ha hb hab
  refine ⟨ht,?_,?_⟩
  · rw [he]
    exact mul_lt_mul_of_pos_right (ms ha hc hv.1) (sub_pos.mpr ht)
  · rw [he]
    exact mul_lt_mul_of_pos_right (ms hc hb hv.2) (sub_pos.mpr ht)

lemma low_chord (κ : Param) (ha : 0 ≤ a) (hb : b ≤ root κ 0) (hab : a < b) :
    Chord (lowD κ a) (lowR κ a) (lin κ a) (lowD κ b) (lowR κ b) (lin κ b) :=
  secant _ _ (lowD' κ) _ _ (Icc_subset_Icc ha hb) hab (lowD_cont κ) (lowR_cont κ)
    (lowD_mono κ) (lin_mono κ)
    (fun _ h => lowD_der κ (ha.trans_lt h.1) (h.2.le.trans hb))
    (fun _ h => lowR_der κ (ha.trans_lt h.1) (h.2.le.trans hb))
    (fun _ h => lowD'_pos κ (ha.trans_lt h.1) (h.2.le.trans hb))

lemma high_chord (κ : Param) (ha : 0 ≤ a) (hab : a < b) :
    Chord (critical κ a) (rho κ a) (curved κ a) (critical κ b) (rho κ b) (curved κ b) :=
  secant _ _ (critical' κ) _ _ (fun _ h => ha.trans h.1) hab (critical_cont κ) (rho_cont κ)
    (critical_mono κ) (curved_mono κ)
    (fun _ h => critical_der κ (ha.trans_lt h.1))
    (fun v h => by rw [← curved_ratio]; exact rho_der κ (ha.trans_lt h.1))
    (fun _ h => critical'_pos κ (ha.trans h.1.le))

lemma high_end (κ : Param) (ha : 0 ≤ a) :
    Chord (critical κ a) (rho κ a) (curved κ a) (boundary κ) (boundary κ) 1 := by
  have hab : a < a+1 := by linarith
  have hb := ha.trans hab.le
  have H := high_chord κ ha hab
  refine ⟨critical_lt κ ha,?_,by linarith only [crit_gap_high κ ha]⟩
  have h : 0 ≤ boundary κ-rho κ (a+1)-curved κ (a+1)*(boundary κ-critical κ (a+1)) := by
    apply ge_of_tendsto (((rho_limit κ).sub_const (rho κ (a+1))).sub
      (((critical_limit κ).sub_const (critical κ (a+1))).const_mul (curved κ (a+1))))
    filter_upwards [eventually_gt_atTop (a+1)] with w hw
    exact sub_nonneg.mpr (high_chord κ hb hw).left.le
  linarith only [h,H.left,mul_le_mul_of_nonneg_right H.rise.le (sub_nonneg.mpr (critical_lt κ hb).le)]

end PL01.Family.Bend
