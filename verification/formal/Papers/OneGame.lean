import Papers.HideAverage
/-! Paper V. One exact value, one relative reading, a measurable random query and
a jointly measurable output rule. The strategy is fixed before the seed is drawn. -/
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


def reply (F : Smooth E) (V : E → E) (p ℓ e : ℝ) : Prop :=
  Admissible F p ℓ ∧ F.f 0=1 ∧ Measurable V ∧ ∀ y, ‖V y-F.g y‖ ≤ e*‖F.g y‖

def rule (out : Ω → ℝ → E → E) :=
  Measurable (fun x : Ω × ℝ × E => out x.1 x.2.1 x.2.2)

def ensures (μ : Measure Ω) (q : Ω → E) (out : Ω → ℝ → E → E) (p ℓ e r : ℝ) :=
  ∀ F V,reply F V p ℓ e → (∫⁻ ω, ENNReal.ofReal
    (F.f (out ω (F.f (q ω)) (V (q ω)))) ∂μ) ≤ ENNReal.ofReal r

def risks (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (p ℓ e : ℝ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (q : Ω → E) (out : Ω → ℝ → E → E),
      IsProbabilityMeasure μ ∧ Measurable q ∧ rule out ∧ ensures μ q out p ℓ e r}

def value (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (p ℓ e : ℝ) := sInf (risks E p ℓ e)

lemma loss_joint (F : Smooth E) (hv : Measurable V) (hq : Measurable q) (ho : rule out) :
    Measurable (Function.uncurry (fun ω T => loss F V (q ω) (out ω) T)) := by
  have h : Measurable (fun z : Ω × Rot E => act z.2 (q z.1)) :=
    meas_act measurable_snd (hq.comp measurable_fst)
  have hy : Measurable (fun z : Ω × Rot E => reading V (q z.1) z.2) := by
    simp only [reading,← act_inv]
    exact meas_act measurable_snd.inv (hv.comp h)
  have hf := F.cont_f.measurable
  unfold rule at ho
  have h' : Measurable (fun z : Ω × Rot E =>
      out z.1 (F.f (act z.2 (q z.1))) (reading V (q z.1) z.2)) :=
    ho.comp (measurable_fst.prodMk ((hf.comp h).prodMk hy))
  exact ENNReal.measurable_ofReal.comp (hf.comp (meas_act measurable_snd h'))

lemma ensures_rotated (ok : ensures μ q out p ℓ e r) (hv : reply F V p ℓ e)
    (T : Rot E) : (∫⁻ ω, loss F V (q ω) (out ω) T ∂μ) ≤ ENNReal.ofReal r := by
  let G := View.model F 0 one_pos (act T)
  have hg (x : E) : G.f x=F.f (act T x) := by simp [G,View.model,View.point]
  have hr : reply G (fun x => reading V x T) p ℓ e := by
    refine ⟨View.admissible one_pos _ hv.1 _,by rw [hg,map_zero,hv.2.1],?_,?_⟩
    · exact (act T).symm.continuous.measurable.comp (hv.2.2.1.comp (act T).continuous.measurable)
    intro x
    have he : G.g x=(act T).symm (F.g (act T x)) := by simp [G,View.model,View.point]
    change ‖reading V x T-G.g x‖ ≤ _
    rw [he,reading,← map_sub,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    exact hv.2.2.2 _
  simpa only [hg,loss,place] using ok _ _ hr

end PL01.Family.Relative.OneQuery.Haar
