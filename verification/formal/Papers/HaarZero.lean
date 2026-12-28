import Papers.Spin
/-! Paper V. The integral of a rotational derivative vanishes.
All derivatives are continuous on a fixed compact parameter set. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {a b x y : E} {θ t ε : ℝ} {m n : ℕ}


abbrev avg (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :=
  law (Rot E)

lemma cont_orbit (x : E) : Continuous (fun T : Rot E => act T x) :=
  cont_act continuous_id continuous_const

lemma average_int {f : Rot E → ℝ} (hf : Continuous f) : Integrable f (avg E) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma spin_mean (H : Axes a b) (x : E) {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ (t : ℝ) (z : E), HasDerivAt (fun θ => f (spin θ a b z)) (g (spin t a b z)) t) :
    ∫ T : Rot E, g (act T x) ∂avg E = 0 := by
  let F := fun θ (T : Rot E) => f (spin θ a b (act T x))
  let G := fun θ (T : Rot E) => g (spin θ a b (act T x))
  have cs (t : ℝ) : Continuous (fun T : Rot E => spin t a b (act T x)) := by
    have := cont_orbit x
    unfold spin left right; fun_prop
  have hc : Continuous (fun v : ℝ × Rot E => G v.1 v.2) := by
    have h := (cont_orbit x).comp (continuous_snd (X:=ℝ))
    change Continuous (fun v : ℝ × Rot E => act v.2 x) at h
    unfold G spin left right
    fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s:=Icc (-1:ℝ) 1 ×ˢ (univ : Set (Rot E))) hc.continuousOn
  have h₁ : Integrable (F 0) (avg E) := average_int (hf.comp (cs _))
  have h₂ : ∀ᶠ t in 𝓝 (0:ℝ), AEStronglyMeasurable (F t) (avg E) :=
    Eventually.of_forall (fun t => (hf.comp (cs t)).aestronglyMeasurable)
  have h₃ : AEStronglyMeasurable (G 0) (avg E) := (hg.comp (cs 0)).aestronglyMeasurable
  have h₄ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F':=G)
    (Icc_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one)
    h₂ h₁ h₃ (Eventually.of_forall (fun T t ht => hC (t,T) ⟨ht,mem_univ _⟩))
    (integrable_const C) (Eventually.of_forall fun T t _ => hd t (act T x))
  have he (t : ℝ) : (∫ T, F t T ∂avg E) = ∫ T, f (act T x) ∂avg E := by
    have h := integral_mul_left_eq_self (μ:=avg E) (fun T => f (act T x)) (H.turn t)
    simpa only [act_mul,H.apply_turn] using h
  have hr := h₄.2
  simp_rw [he] at hr
  simpa [G] using hr.unique (hasDerivAt_const _ _)

end PL01.Family.Relative.OneQuery.Haar
