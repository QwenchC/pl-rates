import PL01.Descent
/-! Radial truncation from PL01.Descent in general real Banach spaces. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.ODESpan
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r t a b : ℝ} {f : ℝ → E → E} {y : ℝ → E} {x : E} {L : ℝ≥0}
def clip (δ : ℝ) (v : E) := (-(max δ ‖v‖)⁻¹ : ℝ) • v

theorem clip_norm {δ : ℝ} (hd : 0 < δ) (v : E) : ‖clip δ v‖ ≤ 1 := by
  have hp : 0 < max δ ‖v‖ := lt_of_lt_of_le hd (le_max_left _ _)
  simp only [clip,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr hp)]
  rw [inv_mul_le_iff₀ hp,mul_one]
  exact le_max_right _ _

theorem clip_lip {δ : ℝ} (hd : 0 < δ) (v w : E) :
    ‖clip δ v-clip δ w‖ ≤ (2/δ)*‖v-w‖ := by
  let s := max δ ‖v‖
  let t := max δ ‖w‖
  have hs : 0 < s := lt_of_lt_of_le hd (le_max_left _ _)
  have ht : 0 < t := lt_of_lt_of_le hd (le_max_left _ _)
  have e1 : s • clip δ v = -v := by
    unfold clip
    rw [smul_smul]
    change (s * -s⁻¹) • v = _
    simp [hs.ne']
  have e2 : t • clip δ w = -w := by
    simp only [clip,smul_smul]
    change (t * -t⁻¹) • w = _
    simp [ht.ne']
  have he : s • (clip δ v-clip δ w) = -(v-w)+(t-s) • clip δ w := by
    rw [smul_sub,e1,sub_smul,e2]
    abel
  have hl : |t-s| ≤ ‖v-w‖ := by
    have hb := abs_le.mp (abs_norm_sub_norm_le v w)
    have hv : ‖v‖ ≤ s := le_max_right _ _
    have hw : ‖w‖ ≤ t := le_max_right _ _
    have hc : δ ≤ s := le_max_left _ _
    have he' : δ ≤ t := le_max_left _ _
    rw [abs_le]
    constructor
    · rw [le_sub_comm]
      simp only [s, max_le_iff]
      constructor <;> linarith [norm_nonneg (v-w)]
    · rw [sub_le_iff_le_add]
      simp only [t, max_le_iff]
      constructor <;> linarith [norm_nonneg (v-w)]
  have hq := norm_add_le (-(v-w)) ((t-s) • clip δ w)
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos hs,norm_neg,norm_smul,Real.norm_eq_abs] at hq
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  have hδ : δ ≤ s := le_max_left _ _
  nlinarith only [hq,hl,mul_le_mul_of_nonneg_left (clip_norm hd w) (abs_nonneg (t-s)),
    mul_le_mul_of_nonneg_right hδ (norm_nonneg (clip δ v-clip δ w))]

def trunc (b : ℝ) (x : E) := (-b) • clip b x
lemma trunc_norm (hb : 0<b) (x : E) : ‖trunc b x‖≤b := by
  rw [trunc,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hb]
  exact mul_le_of_le_one_right hb.le (clip_norm hb _)
lemma trunc_fix (hb : 0<b) (hx : ‖x‖≤b) : trunc b x=x := by
  simp [trunc,clip,smul_smul,max_eq_left hx,hb.ne']
lemma trunc_lip (hb : 0<b) : LipschitzWith 2 (trunc b : E → E) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm,trunc,← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hb]
  refine (mul_le_mul_of_nonneg_left (clip_lip hb x y) hb.le).trans ?_
  norm_num
  field_simp
  exact le_rfl

lemma growth (hd : ∀ t∈Icc 0 r,HasDerivWithinAt y (f t (y t)) (Icc 0 r) t)
    (hb : ∀ t∈Icc 0 r,∀ v : E, ‖f t v‖≤a*‖v‖) (ha : 0≤a)
    (ht : t∈Icc 0 r) : ‖y t‖ ≤ ‖y 0‖ * exp (a*r) := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f:=y) (f':=fun t => f t (y t))
    (K:=a) (ε:=0) (a:=0) (b:=r)
    (fun t h => (hd t h).continuousWithinAt)
    (fun t h => (hd t ⟨h.1,h.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE h.2) (Icc_subset_Icc_left h.1)))
    (le_refl ‖y 0‖) (fun t h => by rw [add_zero];exact hb t ⟨h.1,h.2.le⟩ _)
    t ht
  rw [gronwallBound_ε0,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith [ht.2]) ha)) (norm_nonneg _))
end PL01.Family.ODESpan
