import Papers.OneGame
/-! Paper V. Integrating first over frames and then over private seeds. The same
calculation applies to arbitrary, possibly unbounded, measurable queries. -/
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

variable [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {q : Ω → E} {out : Ω → ℝ → E → E}


def reserve (m n : ℕ) (p c d : ℝ) :=
  2*pen p c/((m:ℝ)-2)+2*pen p d/((n:ℝ)-2)

lemma reserve_nn (hp : 0<p) (hm : 2 < m) (hn : 2<n) (c d : ℝ) :
    0 ≤ reserve m n p c d := by
  have ha : (2:ℝ) < m := by exact_mod_cast hm
  have hb : (2:ℝ)<n := by exact_mod_cast hn
  unfold reserve pen;positivity

namespace Hidden
variable (H : Hidden F V J A B p Q c d)
include H

theorem yao [IsProbabilityMeasure μ] (hV : reply F V p ℓ e)
    (hm : 2 < m) (hn : 2<n) (hq : Measurable q) (ho : rule out)
    (ok : ensures μ q out p ℓ e r) (hr : 0 ≤ r) :
    Q ≤ r+reserve m n p c d := by
  let f := fun ω T => loss F V (q ω) (out ω) T
  have hf : Measurable (Function.uncurry f) := loss_joint F hV.2.2.1 hq ho
  let L := ENNReal.ofReal (reserve m n p c d)
  have h1 (ω : Ω) : ENNReal.ofReal Q ≤ (∫⁻ T, f ω T ∂avg E)+L :=
    H.average hm hn (hf.comp (measurable_const.prodMk measurable_id))
  have h2 := lintegral_mono (μ:=μ) h1
  rw [lintegral_const,measure_univ,mul_one,lintegral_add_left hf.lintegral_prod_right,
    lintegral_const,measure_univ,mul_one,lintegral_lintegral_swap hf.aemeasurable] at h2
  have h3 : (∫⁻ T,∫⁻ ω, f ω T ∂μ ∂avg E) ≤ ENNReal.ofReal r := by
    simpa only [lintegral_const,measure_univ,mul_one] using
      (lintegral_mono (μ:=avg E) (ensures_rotated ok hV))
  have h4 := reserve_nn H.hp hm hn c d
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hr h4)).mp
  rw [ENNReal.ofReal_add hr h4]
  exact h2.trans (add_le_add h3 le_rfl)

theorem obstruction (hV : reply F V p ℓ e) (hm : 2 < m) (hn : 2<n) :
    Q-reserve m n p c d ∈ lowerBounds (risks E p ℓ e) := by
  rintro r ⟨hr,Ω,_,μ,q,out,_,hq,ho,ok⟩
  exact sub_le_iff_le_add.mpr (H.yao hV hm hn hq ho ok hr)

end Hidden

end PL01.Family.Relative.OneQuery.Haar
