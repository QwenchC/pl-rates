import Papers.GameBound
/-! Paper V. The finite uniform strategy belongs to the measurable game.
When e = 0 the bound agrees with the deterministic optimal guarantee. -/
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


lemma uniform_le {j : ℕ} [Nonempty (Fin j)] (f : Fin j → ℝ)
    (hn : ∀ i, 0 ≤ f i) (h : (∑ i,f i)/(j:ℝ) ≤ r) :
    (∫⁻ i, ENNReal.ofReal (f i) ∂(PMF.uniformOfFintype (Fin j)).toMeasure) ≤ ENNReal.ofReal r := by
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (Eventually.of_forall hn),PMF.integral_eq_sum]
  apply ENNReal.ofReal_le_ofReal
  simpa only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    smul_eq_mul,← Finset.mul_sum,div_eq_inv_mul] using h

lemma immediate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (H : Valid p ℓ) (he : 0 ≤ e) (h : ℝ) :
    factorSq p ℓ h e ∈ risks E p ℓ e := by
  let μ := (PMF.uniformOfFintype (Fin 1)).toMeasure
  refine ⟨factor_nonneg H he h,Fin 1,inferInstance,μ,fun _ => 0,fun _ _ v => 0-h • v,
    inferInstance,measurable_const,?_,?_⟩
  · exact measurable_const.sub (measurable_const.smul measurable_snd.snd)
  intro F V hv
  apply uniform_le _ (fun _ => hv.1.nn _)
  simpa using upper H he h (show Instance F p ℓ e 0 (F.f 0) (V 0) from
    ⟨hv.1,hv.2.1,rfl,hv.2.2.2 0⟩)

omit [BorelSpace E] in
lemma finite_below (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (p ℓ e : ℝ) : BddBelow (risks E p ℓ e) :=
  ⟨0,fun _ t => t.1⟩

lemma coordinate_fee (H : Valid p ℓ) (hh : 1<h) (he : 0<e) (hn : 0<n)
    (U : OrthonormalBasis (Fin n) ℝ E) (hε : 0<ε) :
    factorSq p ℓ h e-bonus p ℓ h e/(n:ℝ)+cost p ℓ h e ε ∈ risks E p ℓ e := by
  have h0 := factor_nonneg H he.le h
  have hp := H.hp
  have ht := zero_lt_one.trans hh
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let μ := (PMF.uniformOfFintype (Fin n)).toMeasure
  refine ⟨?_,Fin n,inferInstance,μ,fun i => ε • U i,fun i => output h ε (U i),
    inferInstance,Measurable.of_discrete,?_,?_⟩
  · have h1 : bonus p ℓ h e ≤ factorSq p ℓ h e := by
      obtain ⟨α,C,_,hr,_⟩ := root H hh he
      let t := √(factorSq p ℓ h e)
      have hs : h*e ≤ t := hr.ge.trans' (by
        rw [le_div_iff₀ C.pos];exact mul_le_of_le_one_right (by positivity) C.lt.le)
      have ht' : 0 ≤ t := Real.sqrt_nonneg _
      have h2 : p*h*e ≤ t := by rw [mul_assoc];exact
        (mul_le_of_le_one_left (by positivity) H.hp').trans hs
      exact (mul_le_mul h2 (sub_le_self t (by positivity)) (sub_nonneg.mpr hs) ht').trans
        (Real.mul_self_sqrt h0).le
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hu : bonus p ℓ h e/(n:ℝ) ≤ factorSq p ℓ h e :=
      (div_le_iff₀ (by positivity)).mpr (h1.trans (le_mul_of_one_le_right h0 hn'))
    exact add_nonneg (sub_nonneg.mpr hu) (by unfold cost;positivity)
  · have hu : Measurable (fun x : Fin n × ℝ × E => U x.1) :=
      (show Measurable U from Measurable.of_discrete).comp measurable_fst
    unfold rule output estimate strip
    fun_prop
  intro F V hv
  apply uniform_le _ (fun _ => hv.1.nn _)
  exact coordinate H hh he hn U hε hv.1 hv.2.1 _ (fun i => hv.2.2.2 _)

theorem left_gain (H : Valid p ℓ) (hp : p<1) (he : 0 ≤ e) (he' : e<1)
    (B : Best p ℓ e h) (hn : 0<n) (U : OrthonormalBasis (Fin n) ℝ E) :
    bonus p ℓ h e/(n:ℝ) ≤ factorSq p ℓ h e-value E p ℓ e := by
  have hb := finite_below E p ℓ e
  rcases he.eq_or_lt with h0|h0
  · have hu := csInf_le hb (immediate E H he h)
    rw [show bonus p ℓ h e=0 by simp [bonus,← h0],zero_div]
    exact sub_nonneg.mpr hu
  let f := fun τ => factorSq p ℓ h e-bonus p ℓ h e/(n:ℝ)+cost p ℓ h e τ
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (show Continuous f by unfold f cost;fun_prop).continuousWithinAt
  have hx : value E p ℓ e ≤ f 0 := ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun _ hτ =>
    csInf_le hb (coordinate_fee H (long H hp he he' B) h0 hn U hτ))
  simp only [f,cost,mul_zero,zero_pow (by decide : 2≠0),zero_div,add_zero] at hx
  linarith only [hx]

end PL01.Family.Relative.OneQuery.Haar
