import Papers.WindowBuild
/-! A sufficiently slow turn can be made constant on an arbitrary prescribed ball. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Remote
open ContinuousLinearMap
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [CompleteSpace E] [CompleteSpace V]
variable {q p p' ℓ t s δ a b r : ℝ} {x y : E}

variable {F : Smooth V}
theorem smaller_charge (K R : ℝ) (hl : ℓ < 0) (ha : a ∈ Ioo (0:ℝ) 1) (hp : p < a*p') :
    ∃ δ ∈ Ioc (0:ℝ) 1, Margin p ℓ p' a (charge K δ) ∧ δ*log (1+R^2) < 1/8 := by
  have hh : a*ℓ > ℓ := by nlinarith only [hl,ha.2]
  have hc : Tendsto (charge K) (𝓝[>] 0) (𝓝 0) := by
    simpa only [charge,mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
        (show ContinuousAt (charge K) 0 by unfold charge;fun_prop).tendsto)
  have h1 := hc.eventually (gt_mem_nhds zero_lt_one)
  have h2 := ((tendsto_const_nhds (x:=a)).mul (tendsto_const_nhds.add hc)).eventually
    (gt_mem_nhds (by simpa using ha.2 : a*(1+0)<1))
  have h3 := ((tendsto_const_nhds (x:=a)).mul (tendsto_const_nhds.sub hc)).eventually
    (lt_mem_nhds (by simpa using hh : ℓ<a*(ℓ-0)))
  have h4 := (((tendsto_const_nhds (x:=a)).mul ((tendsto_const_nhds.sub hc).pow 2)).mul
    (tendsto_const_nhds (x:=p'))).eventually (lt_mem_nhds
      (by simpa using hp : p<a*(1-0)^2*p'))
  have hx : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioc 0 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  have h5 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ*log (1+R^2)<1/8 := by
    have h : Continuous (fun δ : ℝ => δ*log (1+R^2)) := by fun_prop
    exact ((h.continuousAt (x:=0)).eventually_lt continuousAt_const (by norm_num)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hc',h2',h3',h4',h5'⟩ := (hx.and (h1.and (h2.and (h3.and (h4.and h5))))).exists
  exact ⟨δ,hδ,⟨ha.1,hc'.le,h2'.le,h3'.le,h4'.le⟩,h5'⟩

theorem Motion.flat_model (R : ℝ) (A : Motion E V) (hf : Admissible F p' ℓ) (hp' : 0 < p')
    (hl : ℓ < 0) (ha : a ∈ Ioo (0:ℝ) 1) (hp : p < a*p') :
    ∃ δ > 0, Local p ℓ a (A.fn F δ) (A.gr F δ) ∧ δ*log (1+R^2) < 1/8 := by
  obtain ⟨K,hK⟩ := uniform_exists A F hf.pl hf.nn hp'
  obtain ⟨δ,hδ,hc,hb⟩ := smaller_charge K R hl ha hp
  exact ⟨δ,hδ.1,hK.local_model hf.lower hl.le (Ioc_subset_Icc_self hδ) hc,hb⟩


omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma plateau {R : ℝ} (hd : 0 < δ) (hs : δ*log (1+R^2)<1/8)
    (hx : ‖x‖ ≤ R) : ramp 3 (slow δ x) = 1 := by
  have hu : log (size x) ≤ log (1+R^2) :=
    log_le_log (by unfold size;positivity)
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) _)
  have hv : 7/8 ≤ root δ x := le_trans (by
    linarith only [hs,mul_le_mul_of_nonneg_left hu hd.le]) (le_max_left _ _)
  apply smoothTransition.one_of_one_le
  unfold slow
  nlinarith

lemma multiplier {f : E → ℝ} {g : E → E}
    (H : Local p ℓ a f g) (ha : 0 < a) :
    Local p ℓ 1 (fun x => a*f x) (fun x => a • g x) := by
  refine ⟨fun x => mul_nonneg ha.le (H.nn x),fun x => ?_,(H.normalized ha).grad,?_,?_⟩
  · rw [one_mul];exact H.normalized_pl ha x
  · intro x y _
    rw [one_mul];exact (H.normalized ha).lip x y
  intro x y _
  rw [one_mul,← smul_sub,real_inner_smul_left]
  exact (H.global_pair ha x y).2

lemma dilation {f : E → ℝ} {g : E → E} (H : Local p ℓ 1 f g) (b : ℝ) :
    Local p ℓ 1 (fun x => exp (-b)^2*f (exp b • x)) (fun x => exp (-b) • g (exp b • x)) := by
  have h1 := exp_pos b
  have h2 := exp_pos (-b)
  refine ⟨fun x => mul_nonneg (sq_nonneg _) (H.nn _),?_,?_,?_,?_⟩
  · intro x
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h2,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (H.pl (exp b • x)) (sq_nonneg (exp (-b)))]
  · intro x
    have h := Ties.input_grad (x:=x) (f:=f) (v:=g (exp b • x)) (exp b) 0
      (by rw [sub_zero];exact H.grad _)
    simp only [sub_zero] at h
    have hh := Ties.scalar_grad h (exp (-b)^2)
    rwa [smul_smul,show exp (-b)^2*exp b=exp (-b) by rw [exp_neg];field_simp] at hh
  · intro x y _
    have h := (H.global_pair one_pos (exp b • x) (exp b • y)).1
    rw [one_mul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos h1] at h
    rw [one_mul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos h2,exp_neg,inv_mul_le_iff₀ h1]
    exact h
  intro x y _
  have h := (H.global_pair one_pos (exp b • x) (exp b • y)).2
  rw [one_mul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos h1,real_inner_smul_right] at h
  rw [one_mul,← smul_sub,real_inner_smul_left,exp_neg,le_inv_mul_iff₀ h1]
  apply le_of_mul_le_mul_left _ h1
  linarith only [h]

end PL01.Family.Remote
