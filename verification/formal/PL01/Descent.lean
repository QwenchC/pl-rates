import Mathlib
/-! Uniformly bounded descent fields and scalar comparison on a Hilbert space. -/
open Set Filter Asymptotics Metric
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace PL01
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [CompleteSpace E]

/-- A differentiable objective with normalized smoothness. -/
structure Smooth (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] where
  f : E → ℝ
  g : E → E
  grad : ∀ x, HasGradientAt f (g x) x
  lip : ∀ x y, ‖g x-g y‖ ≤ ‖x-y‖

/-- PL is used with the target value already subtracted. -/
def PL (F : Smooth E) (p : ℝ) := ∀ x, 2*p*F.f x ≤ ‖F.g x‖^2

theorem apply_chain {f : E → ℝ} {φ : ℝ → E} {x : ℝ} {s : Set ℝ} {v g : E}
    (hf : HasGradientAt f g (φ x)) (hφ : HasDerivWithinAt φ v s x) :
    HasDerivWithinAt (fun t => f (φ t)) ⟪g,v⟫ s x :=
  hf.hasFDerivAt.comp_hasDerivWithinAt x hφ

theorem apply_chain_at {f : E → ℝ} {φ : ℝ → E} {x : ℝ} {v g : E}
    (hf : HasGradientAt f g (φ x)) (hφ : HasDerivAt φ v x) :
    HasDerivAt (fun t => f (φ t)) ⟪g,v⟫ x :=
  hf.hasFDerivAt.comp_hasDerivAt x hφ

lemma compare_Icc {f h f' h' : ℝ → ℝ} {a b : ℝ} (initial : f a ≤ h a)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hh : ∀ t ∈ Icc a b, HasDerivWithinAt h (h' t) (Icc a b) t)
    (hcomp : ∀ t ∈ Icc a b, f' t ≤ h' t) : ∀ t ∈ Icc a b, f t ≤ h t := by
  intro t ht
  have rat : AntitoneOn (fun x => f x - h x) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => f' x - h' x) (convex_Icc _ _)
    · exact fun x hx => ((hf x hx).sub (hh x hx)).continuousWithinAt
    · intro x hx
      have xx := interior_subset hx
      exact ((hf x xx).sub (hh x xx)).mono interior_subset
    · exact fun x hx => sub_nonpos.mpr (hcomp x (interior_subset hx))
  have H := rat (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  exact sub_nonpos.mp (H.trans (sub_nonpos.mpr initial))

theorem Smooth.quadratic (F : Smooth E) (x v : E) :
    |F.f (x+v)-F.f x-⟪F.g x,v⟫| ≤ ‖v‖^2/2 := by
  let f (t : ℝ) := F.f (x+t • v)
  let B (t : ℝ) := f t - F.f x - t*⟪F.g x,v⟫
  let C (t : ℝ) := t^2/2*‖v‖^2
  let B' (t : ℝ) := ⟪F.g (x+t • v)-F.g x,v⟫
  let C' (t : ℝ) := t*‖v‖^2
  have hB (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt B (B' t) (Icc 0 1) t := by
    have hp : HasDerivAt (fun s : ℝ => x+s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    have hd : HasDerivAt f ⟪F.g (x+t • v),v⟫ t := apply_chain_at (F.grad _) hp
    unfold B' B
    rw [inner_sub_left]
    simpa [Pi.sub_def] using ((hd.sub_const (F.f x)).sub ((hasDerivAt_id' t).mul_const
      ⟪F.g x,v⟫)).hasDerivWithinAt (s:=Icc 0 1)
  have hC (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt C (C' t) (Icc 0 1) t := by
    apply HasDerivAt.hasDerivWithinAt
    unfold C C'
    convert! (((hasDerivAt_id' t).pow 2).div_const 2).mul_const (‖v‖^2) using 1
    ring
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |B' t| ≤ C' t := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h := F.lip (x+t • v) x
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at h
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg v)).trans (by unfold C'; exact le_of_eq (by ring))
  have hu := compare_Icc (by simp [B,C,f]) hB hC
    (fun t ht => (abs_le.mp (hs t ht)).2) 1 (by norm_num)
  have hl := compare_Icc (by simp [B,C,f]) (fun t ht => (hB t ht).neg) hC
    (fun t ht => neg_le.mp (abs_le.mp (hs t ht)).1) 1 (by norm_num)
  rw [abs_le]
  constructor
  · simpa [B,f,C,div_mul_eq_mul_div] using neg_le.mp hl
  · simpa [B,f,C,div_mul_eq_mul_div] using hu

def clip (δ : ℝ) (v : E) := (-(max δ ‖v‖)⁻¹ : ℝ) • v

omit [CompleteSpace E] in
theorem clip_norm {δ : ℝ} (hd : 0 < δ) (v : E) : ‖clip δ v‖ ≤ 1 := by
  have hp : 0 < max δ ‖v‖ := lt_of_lt_of_le hd (le_max_left _ _)
  simp only [clip,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr hp)]
  rw [inv_mul_le_iff₀ hp,mul_one]
  exact le_max_right _ _

omit [CompleteSpace E] in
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

/-- A clipped negative gradient integrates on an arbitrary finite interval.
A strict barrier above the target avoids a uniqueness assumption on level sets. -/
theorem clipped_descent {f : E → ℝ} {g : E → E} {L a w S : ℝ} (x : E)
    (grad : ∀ u, HasGradientAt f (g u) u)
    (L0 : 0 ≤ L) (lip : ∀ u v, ‖g u-g v‖ ≤ L*‖u-v‖)
    (a0 : 0 < a) (S0 : 0 < S) (hs : a*S < w)
    (level : ∀ t ∈ Icc (0:ℝ) S, ∀ u, f x - w*t + a/2*t^2 < f u → w-a*t < ‖g u‖) :
    ∃ Y V : ℝ → E, Y 0 = 0 ∧
      (∀ t ∈ Icc (0:ℝ) S, HasDerivWithinAt Y (V t) (Icc 0 S) t ∧ ‖V t‖ ≤ 1) ∧
      ∀ t ∈ Icc (0:ℝ) S, f (x+Y t) ≤ f x - w*t + a/2*t^2 := by
  let δ := w-a*S
  have hδ : 0 < δ := sub_pos.mpr hs
  let F := fun u => clip δ (g u)
  let J : ℝ≥0 := ⟨2/δ*L, by positivity⟩
  have hf : LipschitzWith J F := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm, dist_eq_norm]
    refine (clip_lip hδ (g u) (g v)).trans ?_
    change 2/δ*‖g u-g v‖ ≤ 2/δ*L*‖u-v‖
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (lip u v) (by positivity)
  let t₀ : Icc (0:ℝ) S := ⟨0, left_mem_Icc.mpr S0.le⟩
  let A : ℝ≥0 := ⟨S,S0.le⟩
  have flow : IsPicardLindelof (fun _ => F) t₀ x A 0 1 J := by
    apply IsPicardLindelof.of_time_independent _ hf.lipschitzOnWith
    · simp only [NNReal.coe_one,NNReal.coe_zero,t₀,sub_zero,sub_self,max_eq_left S0.le,one_mul]
      exact le_rfl
    · intro u _
      simpa [F] using clip_norm hδ (g u)
  obtain ⟨U,hU,hD⟩ := flow.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change U 0 = x at hU
  change ∀ t ∈ Icc (0:ℝ) S, HasDerivWithinAt U (F (U t)) (Icc 0 S) t at hD
  refine ⟨fun t => U t - x,fun t => F (U t),sub_eq_zero.mpr hU,?_,?_⟩
  · exact fun t ht => ⟨(hD t ht).sub_const _,clip_norm hδ _⟩
  intro t ht
  simp only [add_sub_cancel]
  have hgf (r : ℝ) (hr : r ∈ Icc (0:ℝ) S) :=
    apply_chain (grad _) (hD r hr)
  by_contra! hn
  let ε := f (U t) - (f x-w*t+a/2*t^2)
  have hε : 0 < ε := sub_pos.mpr hn
  let B (r : ℝ) := f x-w*r+a/2*r^2+ε/2
  have dh (r : ℝ) : HasDerivAt B (-(w-a*r)) r := by
    unfold B
    convert! (((hasDerivAt_id' r).const_mul w).const_sub (f x) |>.add
      (((hasDerivAt_id' r).pow 2).const_mul (a/2)) |>.add_const (ε/2)) using 1
    ring
  have bound (r : ℝ) (hr : r ∈ Ico (0:ℝ) S) (he : f (U r) = B r) :
      ⟪g (U r),F (U r)⟫ < -(w-a*r) := by
    have hh := level r ⟨hr.1,hr.2.le⟩ (U r) (by unfold B at he; linarith)
    have hn' : δ < ‖g (U r)‖ := lt_of_le_of_lt
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hr.2.le a0.le) w) hh
    have hn0 := hδ.trans hn'
    simp only [F, clip, max_eq_right hn'.le, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    rw [neg_mul, inv_mul_eq_div, sq, mul_div_cancel_right₀ _ hn0.ne']
    exact neg_lt_neg hh
  have hx : f (U 0) ≤ B 0 := by rw [hU]; unfold B; linarith
  have hcomp := image_le_of_deriv_right_lt_deriv_boundary'
      (f := fun r => f (U r)) (f' := fun r => ⟪g (U r), F (U r)⟫)
      (B := B) (B' := fun r => -(w-a*r))
      (fun r hr => (hgf r hr).continuousWithinAt)
      (fun r hr => (hgf r ⟨hr.1,hr.2.le⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hr.2) (Icc_subset_Icc_left hr.1)))
      hx (fun r _ => (dh r).continuousAt.continuousWithinAt)
      (fun r _ => (dh r).hasDerivWithinAt) bound ht
  change f (U t) ≤ f x-w*t+a/2*t^2+ε/2 at hcomp
  unfold ε at *
  linarith

end PL01
