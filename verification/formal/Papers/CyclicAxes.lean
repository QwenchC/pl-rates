import Papers.AdaptiveAxes
/-! A cyclic shift is enough for dimension-uniform finite-difference recovery. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}


section
variable [NeZero d] (U : OrthonormalBasis (Fin d) ℝ E) (hn : n≤d)

def cyclic (s : Fin d) (j : Fin n) := U (s+Fin.castLE hn j)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma cyclic_orth (s : Fin d) : Orthonormal ℝ (cyclic U hn s) :=
  U.orthonormal.comp (fun j => s+Fin.castLE hn j)
    ((Equiv.addLeft s).injective.comp (Fin.castLE_injective hn))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma aggregate (g : E) :
    ∑ s,∑ j,⟪g,cyclic U hn s j⟫^2=(n:ℝ)*‖g‖^2 := by
  rw [Finset.sum_comm]
  have hi (j : Fin n) : (∑ s,⟪g,cyclic U hn s j⟫^2)=‖g‖^2 := by
    rw [← Sphere.sum_sq U]
    exact Fintype.sum_equiv (Equiv.addRight (Fin.castLE hn j)) _ _
      (fun s => by rw [real_inner_comm];rfl)
  simp [hi]

omit [MeasurableSpace E] [BorelSpace E] in
lemma sum_loss {τ : ℝ} {F : Smooth E} (H : Admissible F 1 ℓ) (h0 : F.f 0=1) (ht : 0<τ) :
    (∑ s,F.f (-sample F τ (cyclic U hn s)))/(d:ℝ) ≤ 1-(n:ℝ)/d+(n:ℝ)*τ^2/8 := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => sample_le H h0 ht (cyclic_orth U hn s))
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,aggregate U hn,
    unit_energy H,h0,Finset.sum_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at hs
  rw [div_le_iff₀ (by positivity : 0 < (d:ℝ)),add_mul,sub_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [hs]

include U hn in
theorem value_queries {τ : ℝ} (ht : 0<τ) (k : ℕ) (ℓ e : ℝ) :
    1-(n:ℝ)/d+(n:ℝ)*τ^2/8 ∈ bounds E (k+n) 1 ℓ e := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨P,hP⟩ := collect n k τ (fun _ : Fin d => (0:E)) measurable_const
    (cyclic U hn) (fun _ => Measurable.of_discrete)
  have h1 : (n:ℝ)/d ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hn)
  refine ⟨add_nonneg (sub_nonneg.mpr h1) (by positivity),Fin d,inferInstance,
    (PMF.uniformOfFintype (Fin d)).toMeasure,P,inferInstance,?_⟩
  intro F H h0 B m R _ b
  unfold risk
  simp_rw [hP F B m R,zero_add]
  exact uniform_le _ (fun _ => H.nn _) (sum_loss U hn H h0 ht)

end

theorem value_only (hd : 0<d) (hn : n≤d) (k : ℕ) (ℓ e : ℝ) :
    WN d (k+n) 1 ℓ e ≤ 1-(n:ℝ)/d := by
  have : NeZero d := ⟨hd.ne'⟩
  let f := fun τ : ℝ => 1-(n:ℝ)/d+(n:ℝ)*τ^2/8
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (show Continuous f by unfold f;fun_prop).continuousWithinAt
  have hx : WN d (k+n) 1 ℓ e ≤ f 0 := ge_of_tendsto ht
    (eventually_mem_nhdsWithin.mono fun _ hτ =>
      min_le (value_queries (EuclideanSpace.basisFun (Fin d) ℝ) hn hτ k ℓ e))
  simpa [f] using hx

theorem recovery (hd : 0<d) (hn : d≤n) (ℓ e : ℝ) : WN d n 1 ℓ e=0 := by
  have hx := value_only hd (le_refl d) (n-d) ℓ e
  rw [Nat.sub_add_cancel hn,div_self (by positivity),sub_self] at hx
  exact le_antisymm hx (nonneg _ _ _ _ _)

end PL01.Family.Relative.OneQuery.Haar.Many
