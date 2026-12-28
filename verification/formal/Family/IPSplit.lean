import Family.IPMerge
/-! Convex case: merging independent successor chains without cross tests. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

variable {a m : ℝ} {S : Set (Site E)} {K : Set (E × ℝ)} {F : Smooth E}

lemma factor_lt {t : ℝ} (ha : 0 < a) (hm : m ≤ 1/2)
    (ht : 0 < t) (ht' : t < 1) : factor a m t < 1 := by
  rw [factor,div_lt_iff₀ (den_pos ha hm ht ht')]
  have h1 : 0 < 1-m*t := by nlinarith
  unfold denominator
  linarith only [mul_pos (mul_pos ha ht) h1]

lemma factor_pos {t : ℝ} (ha : 0 < a) (hm : m ≤ 1/2)
    (ht : 0 < t) (ht' : t < 1) : 0 < factor a m t :=
  div_pos (by positivity) (den_pos ha hm ht ht')

lemma factor_le {t : ℝ} (ha : 0 < a) (hm : m ≤ 0) (hs : 0 ≤ a+m)
    (ht : 0 < t) (ht' : t < 1) : factor a m t*(1-m*t) ≤ 1 := by
  rw [factor,div_mul_eq_mul_div,div_le_iff₀ (den_pos ha (by linarith) ht ht')]
  unfold denominator
  linarith only [mul_nonneg hs ht.le]

omit [CompleteSpace E] in
lemma variance {t : ℝ} (ha : 0 < a) (hm : m ≤ 0) (hs : 0 ≤ a+m)
    (ht : 0 < t) (ht' : t < 1) (y z : E) :
    m/8*‖z‖^2-‖z-y‖^2/(8*t) ≤ factor a m t*(m/8*‖y‖^2) := by
  have h : 0 < 1-m*t := by nlinarith
  have h1 := sq_nonneg ‖(1-m*t) • z-y‖
  rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos h,mul_pow] at h1
  have h2 := mul_nonneg (mul_nonneg (neg_nonneg.mpr hm) ht.le)
    (mul_nonneg (sub_nonneg.mpr (factor_le ha hm hs ht ht')) (sq_nonneg ‖y‖))
  rw [norm_sub_sq_real]
  apply le_of_mul_le_mul_left _ (mul_pos (show 0 < 8*t by positivity) h)
  field_simp
  linarith only [h1,h2]

omit [CompleteSpace E] in
lemma Next.merge {t : ℝ} {u v w z : E × ℝ}
    (ha : 0 < a) (hm : m ≤ 0) (hs : 0 ≤ a+m)
    (ht : 0 < t) (ht' : t < 1) (h1 : Next a m t u w) (h2 : Next a m t v z) :
    Next a m t (half u v) (half w z) := by
  have he : (half w z).1-(half u v).1 = (1/2 : ℝ) • ((w.1-u.1)+(z.1-v.1)) := by
    simp only [half,Prod.fst_add,Prod.smul_fst]
    module
  have h3 := variance ha hm hs ht ht' (v.1-u.1) (z.1-w.1)
  rw [show z.1-w.1-(v.1-u.1) = -((w.1-u.1)-(z.1-v.1)) by abel,norm_neg,
    norm_sub_sq_real (w.1-u.1)] at h3
  unfold Next at *
  rw [energy_half,energy_half,he,norm_smul,Real.norm_eq_abs,
    abs_of_pos (show (0:ℝ)<1/2 by norm_num),mul_pow,norm_add_sq_real]
  field_simp at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

/-- A collection need not contain a single midpoint. -/
structure Sprouts (a m : ℝ) (S : Set (Site E)) (K : Set (E × ℝ)) (o : E) : Prop where
  first : ∀ s ∈ S, s.lift m ∈ K
  base : ∀ u ∈ K, -m/2*‖u.1-o‖^2 ≤ energy m u
  contact : ∀ s ∈ S, Support K m (s.lift m) s.g
  step : ∀ u ∈ K, ∀ n : ℕ, ∃ v ∈ K, Next a m (time n) u v

inductive MidGen (K : Set (E × ℝ)) : E × ℝ → Prop
  | base {u} (hu : u ∈ K) : MidGen K u
  | pair {u v} (hu : MidGen K u) (hv : MidGen K v) : MidGen K (half u v)

variable {o : E}

omit [CompleteSpace E] in
lemma MidGen.contact {u : E × ℝ} {g : E} (hs : Support K m u g) :
    Support {v | MidGen K v} m u g := by
  intro v hv
  change MidGen K v at hv
  induction hv with
  | base h => exact hs _ h
  | pair _ _ h1 h2 =>
    simp only [half,Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,smul_eq_mul,
      inner_sub_right,inner_add_right,real_inner_smul_right] at h1 h2 ⊢
    linarith only [h1,h2]

omit [CompleteSpace E] in
lemma Sprouts.complete (ha : 0 < a) (hm : m ≤ 0) (hs : 0 ≤ a+m)
    (H : Sprouts a m S K o) : Rules a m S {v | MidGen K v} := by
  refine ⟨fun s h => .base (H.first s h),fun v hv => ?_,
    fun s h => MidGen.contact (H.contact s h),fun _ h _ f => .pair h f,fun v hv n => ?_⟩
  · have h : Support K m (o,m/2*‖o‖^2) 0 := by
      rw [support_iff]
      intro u hu
      simpa [energy,neg_div] using H.base u hu
    have h1 := (MidGen.contact h).weak hv
    simp only [energy,inner_zero_left] at h1 ⊢
    linarith only [h1,mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg ‖v.1-o‖)]
  · change MidGen K v at hv
    induction hv with
    | base h =>
      obtain ⟨w,hw,hn⟩ := H.step _ h n
      exact ⟨w,.base hw,hn⟩
    | pair _ _ h1 h2 =>
      obtain ⟨w,hw,hn⟩ := h1
      obtain ⟨z,hz,hz'⟩ := h2
      exact ⟨half w z,.pair hw hz,Next.merge ha hm hs (time_pos n) (time_lt n) hn hz'⟩
