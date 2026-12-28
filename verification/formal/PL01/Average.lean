import PL01.Basin
import PL01.Regularity
/-! Compactly supported C-infinity averages. Only continuity is needed
for integration of the gradient, since we average global quadratic bounds. -/
open Set Real Filter Metric MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01
namespace Avg
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

variable (φ : ContDiffBump (0 : E))

def avg (f : E → W) : W := ∫ t, φ.normed .addHaar t • f t ∂Measure.addHaar

omit [CompleteSpace W] in
lemma integrable {f : E → W} (hf : Continuous f) :
    Integrable (fun t => φ.normed .addHaar t • f t) Measure.addHaar :=
  (φ.continuous_normed.smul hf).integrable_of_hasCompactSupport
    φ.hasCompactSupport_normed.smul_right

lemma const (u : W) : avg φ (fun _ => u) = u := φ.integral_normed_smul .addHaar u

omit [CompleteSpace W] in
lemma sub {f g : E → W} (hf : Continuous f) (hg : Continuous g) :
    avg φ (fun t => f t-g t)=avg φ f-avg φ g := by
  unfold avg
  simp_rw [smul_sub]
  exact integral_sub (integrable φ hf) (integrable φ hg)

omit [CompleteSpace W] in
lemma add {f g : E → W} (hf : Continuous f) (hg : Continuous g) :
    avg φ (fun t => f t+g t)=avg φ f+avg φ g := by
  unfold avg
  simp_rw [smul_add]
  exact integral_add (integrable φ hf) (integrable φ hg)

lemma cmul (b : ℝ) (f : E → ℝ) :
    avg φ (fun t => b*f t)=b*avg φ f := by
  unfold avg
  simp_rw [smul_eq_mul,mul_left_comm (φ.normed .addHaar _) b]
  exact integral_const_mul _ _

lemma support {t : E} (ht : φ.normed .addHaar t ≠ 0) : ‖t‖ < φ.rOut := by
  have h : t ∈ Function.support (φ.normed Measure.addHaar) := ht
  rwa [φ.support_normed_eq,mem_ball,dist_zero_right] at h

lemma mono {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, ‖t‖ < φ.rOut → f t ≤ g t) : avg φ f ≤ avg φ g := by
  apply integral_mono (integrable φ hf) (integrable φ hg)
  intro t
  by_cases ht : φ.normed .addHaar t = 0
  · simp [ht]
  exact mul_le_mul_of_nonneg_left (h t (support φ ht)) (φ.nonneg_normed _)

lemma inner_avg [CompleteSpace E] {f : E → E} (hf : Continuous f) (u : E) :
    avg φ (fun t => ⟪f t,u⟫) = ⟪avg φ f,u⟫ := by
  have h := integral_inner (𝕜:=ℝ) (integrable φ hf) u
  simp only [real_inner_smul_right] at h
  simpa only [avg,real_inner_comm u,smul_eq_mul] using h

omit [CompleteSpace W] in
lemma bound {f : E → W} {c : ℝ} (h : ∀ t, ‖t‖ < φ.rOut → ‖f t‖ ≤ c) :
    ‖avg φ f‖ ≤ c := by
  refine le_trans ?_ (const φ c).le
  apply norm_integral_le_of_norm_le (integrable φ continuous_const)
  filter_upwards with t
  by_cases ht : φ.normed .addHaar t = 0
  · simp [ht]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed t)]
  exact mul_le_mul_of_nonneg_left (h t (support φ ht)) (φ.nonneg_normed _)

omit [CompleteSpace W] in
lemma dist_le {f g : E → W} (hf : Continuous f) (hg : Continuous g) {c : ℝ}
    (h : ∀ t, ‖t‖ < φ.rOut → ‖f t-g t‖ ≤ c) : ‖avg φ f-avg φ g‖ ≤ c := by
  rw [← sub φ hf hg]
  exact bound φ h

lemma smooth {f : E → ℝ} (hf : Continuous f) :
    ContDiff ℝ ∞ (fun x => avg φ (fun t => f (x-t))) := by
  exact (φ.hasCompactSupport_normed (μ:=Measure.addHaar)).contDiff_convolution_left
    (lsmul ℝ ℝ) φ.contDiff_normed hf.locallyIntegrable
end Avg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma Smooth.cont_f (F : Smooth E) : Continuous F.f :=
  continuous_iff_continuousAt.mpr (fun _ => (F.grad _).hasFDerivAt.continuousAt)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
namespace Smooth
open Avg
variable (F : Smooth E) (φ : ContDiffBump (0 : E))

def avf (x : E) := avg φ (fun t => F.f (x-t))
def avgG (x : E) := avg φ (fun t => F.g (x-t))
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma avf_cont (x : E) : Continuous (fun t => F.f (x-t)) :=
  F.cont_f.comp (continuous_const.sub continuous_id)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma avgG_cont (x : E) : Continuous (fun t => F.g (x-t)) :=
  F.cont.comp (continuous_const.sub continuous_id)

lemma avg_lip (x y : E) : ‖F.avgG φ x-F.avgG φ y‖ ≤ ‖x-y‖ := by
  apply Avg.dist_le φ (F.avgG_cont x) (F.avgG_cont y)
  intro t _
  simpa using F.lip (x-t) (y-t)

lemma avg_close (x : E) : ‖F.avgG φ x-F.g x‖ ≤ φ.rOut := by
  nth_rw 1 [show F.g x=avg φ (fun _ => F.g x) from (Avg.const φ _).symm]
  apply Avg.dist_le φ (F.avgG_cont x) continuous_const
  intro t ht
  apply (F.lip (x-t) x).trans
  rw [show x-t-x = -t by abel,norm_neg]
  exact ht.le

lemma avg_tangent {x y : E} (b : ℝ)
    (h : ∀ t, ‖t‖ < φ.rOut →
      F.f (x-t)+⟪F.g (x-t),y-x⟫+b ≤ F.f (y-t)) :
    F.avf φ x + ⟪F.avgG φ x,y-x⟫ + b ≤ F.avf φ y := by
  have hi : Continuous (fun t => ⟪F.g (x-t),y-x⟫) := (F.avgG_cont x).inner continuous_const
  have hh := Avg.mono φ (((F.avf_cont x).add hi).add continuous_const) (F.avf_cont y) h
  erw [Avg.add φ ((F.avf_cont x).add hi) continuous_const,Avg.const,
    Avg.add φ (F.avf_cont x) hi,Avg.inner_avg φ (F.avgG_cont x)] at hh
  exact hh

def mollify : Smooth E where
  f := F.avf φ
  g := F.avgG φ
  lip := F.avg_lip φ
  grad := by
    intro x
    apply grad_of_lower (c:=1/2) (L:=1) (by norm_num) zero_lt_one
    · simpa only [one_mul] using F.avg_lip φ
    intro u v
    have h := F.avg_tangent φ (x:=u) (y:=u+v) (-(1/2)*‖v‖^2) (by
      intro t ht
      have hh := (abs_le.mp (F.quadratic (u-t) v)).1
      rw [add_sub_cancel_left,show u+v-t=u-t+v by abel]
      linarith only [hh])
    rw [add_sub_cancel_left] at h
    linarith only [h]

lemma mollify_smooth : ContDiff ℝ ∞ (F.mollify φ).f :=
  Avg.smooth φ F.cont_f
end Smooth
end PL01
