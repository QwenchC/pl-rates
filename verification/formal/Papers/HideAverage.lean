import Papers.HideOutput
/-! Paper V. Conditional reflection and integration using nonnegative extended integrals.
No moment assumption on the algorithm's output is needed. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {a b x y : E} {θ t ε : ℝ} {m n : ℕ}

variable {B : Fin n → E}

variable {J : Fin 2 → E} {c : ℝ}

variable {A : Fin m → E} {p ℓ e Q r s h d : ℝ}
  {F : Smooth E} {V : E → E} {u z y' : E}


lemma average_pair {G : Type*} [MeasurableSpace G] [Group G] [MeasurableMul₂ G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {f : G → ℝ≥0∞} (hf : Measurable f) (L : G) {b h : ℝ≥0∞}
    (hl : ∀ S,2*b ≤ f S+f (L*S)+2*h) :
    b ≤ (∫⁻ S,f S ∂μ)+h := by
  have h₀ : Measurable (fun S => f S+f (L*S)) := hf.add (hf.comp (measurable_const.mul measurable_id))
  have hm : (∫⁻ _ : G,2*b ∂μ) ≤ ∫⁻ S,f S+f (L*S)+2*h ∂μ := lintegral_mono hl
  rw [lintegral_const,measure_univ,mul_one,
    lintegral_add_left h₀,
    lintegral_add_left hf,lintegral_mul_left_eq_self,lintegral_const,measure_univ,mul_one,
    ← two_mul,← mul_add] at hm
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞)≠0) (by simp)).mp hm

def conditional (x : E) (f : Rot E → ℝ≥0∞) (T : Rot E) :=
  ∫⁻ S : fix x, f (T*(S:Rot E)) ∂law (fix x)

lemma joint (x : E) {f : Rot E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry (fun T : Rot E => fun S : fix x => f (T*(S:Rot E)))) :=
  hf.comp (measurable_fst.mul (measurable_subtype_coe.comp measurable_snd))

lemma marginal (x : E) {f : Rot E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ T,conditional x f T ∂avg E=∫⁻ T,f T ∂avg E := by
  unfold conditional
  rw [lintegral_lintegral_swap (joint x hf).aemeasurable]
  simp only [lintegral_mul_right_eq_self,lintegral_const,measure_univ,mul_one]

namespace Hidden
variable (H : Hidden F V J A B p Q c d)
include H
variable {out : ℝ → E → E}

lemma paired (T : Rot E) (hf : Measurable (loss F V x out)) :
    ENNReal.ofReal Q ≤ conditional x (loss F V x out) T + error J A B p c d (act T x) := by
  obtain ⟨L,hl⟩ := reflected (F:=F) (V:=V) (x:=x) T out
  have hm : Measurable (fun S : fix x => loss F V x out (T*(S:Rot E))) :=
    hf.comp (measurable_const.mul measurable_subtype_coe)
  apply average_pair hm L
  intro S
  obtain ⟨r,s,h⟩ := hl S
  exact H.pair h

omit H in
lemma error_avg (H : Hidden F V J A B p Q c d)
    (hm : 2 < m) (hn : 2<n) (x : E) :
    ∫⁻ T,error J A B p c d (act T x) ∂avg E ≤
      ENNReal.ofReal (2*pen p c/((m:ℝ)-2)+2*pen p d/((n:ℝ)-2)) := by
  have ha : (2:ℝ) < m := by exact_mod_cast hm
  have hb : (2:ℝ)<n := by exact_mod_cast hn
  have hp := H.hp
  have hc : 0 ≤ pen p c := by unfold pen;positivity
  have hd : 0 ≤ pen p d := by unfold pen;positivity
  unfold error
  rw [lintegral_add_left (leak_meas _ _ _ _),ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (leak_average H.first hm hc x) (leak_average H.second hn hd x)

theorem average (hm : 2 < m) (hn : 2<n) (hf : Measurable (loss F V x out)) :
    ENNReal.ofReal Q ≤ (∫⁻ T,loss F V x out T ∂avg E)+
      ENNReal.ofReal (2*pen p c/((m:ℝ)-2)+2*pen p d/((n:ℝ)-2)) := by
  have hh := lintegral_mono (μ:=avg E) (fun T => H.paired T hf)
  have hc : Measurable (conditional x (loss F V x out)) := (joint x hf).lintegral_prod_right
  rw [lintegral_const,measure_univ,mul_one,lintegral_add_left hc,marginal x hf] at hh
  exact hh.trans (add_le_add le_rfl (H.error_avg hm hn x))
end Hidden

end PL01.Family.Relative.OneQuery.Haar
