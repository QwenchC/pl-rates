import Family.Quad
/-! Optimal comparison for every finite-dimensional quadratic decomposition for p ≥ 1. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

variable {p ℓ β k q : ℝ} {A P : E →ₗ[ℝ] E}

set_option maxHeartbeats 900000 in
omit [CompleteSpace E] in
lemma Quad.harmonic (J : Quad A P p ℓ β) (ht : 0 < β) (hb : β ≤ 1)
    (hk : 0 ≤ k) (hl : -k ≤ ℓ) (v z : E) :
    β*k*(⟪A v,v⟫-⟪P v,v⟫) ≤
    (β+k)*(1-β)*(β*⟪A z,z⟫+k*‖v-z‖^2) := by
  let a := 1-β
  let b := β+k
  have ha : 0 ≤ a := sub_nonneg.mpr hb
  have hh : 0 < b := add_pos_of_pos_of_nonneg ht hk
  have h1 := J.hi (v-a • z)
  have h2 := J.prox z
  let y := k • v - b • z
  have h3 : ⟪P y,y⟫ ≤ ⟪A y,y⟫+b*‖y‖^2 := by
    apply (J.lo y).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by unfold b;linarith) (sq_nonneg _))
  unfold y at h3
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,J.symmA z v,J.symmP z v,
    norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg hk,
    abs_of_nonneg ha,abs_of_pos hh] at h1 h3 ⊢
  have e1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hk hh.le)
  have e2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ b*a*β*(1+k) by positivity)
  have e3 := mul_le_mul_of_nonneg_left h3 ha
  apply le_of_mul_le_mul_left _ (show 0 < 1+k by positivity)
  unfold a b at e1 e2 e3
  linarith only [e1,e2,e3]

variable [FiniteDimensional ℝ E]
omit [CompleteSpace E] in
theorem Quad.weight_bound (J : Quad A P p ℓ β) (hp : 0 < p) (ht : 0 < β)
    (hb : β ≤ 1) (hk : 0 ≤ k) (hl : -k ≤ ℓ) (v : E) :
    (β*p+k)*(⟪A v,v⟫-⟪P v,v⟫) ≤ (β+k)*(1-β)*⟪A v,v⟫ := by
  suffices h : ∀ c : ℝ, k < c →
      (β*p+c)*(⟪A v,v⟫-⟪P v,v⟫) ≤ (β+c)*(1-β)*⟪A v,v⟫ by
    have h1 : ContinuousWithinAt (fun c : ℝ => (β*p+c)*(⟪A v,v⟫-⟪P v,v⟫)) (Ioi k) k := by fun_prop
    have h2 : ContinuousWithinAt (fun c : ℝ => (β+c)*(1-β)*⟪A v,v⟫) (Ioi k) k := by fun_prop
    exact le_of_tendsto_of_tendsto h1 h2 (eventually_mem_nhdsWithin.mono h)
  intro c hc
  have hc' := lt_of_le_of_lt hk hc
  obtain ⟨z,hz⟩ := J.prox_aux hp (div_pos hc' ht) v
  have hh := J.harmonic ht hb hc'.le (by linarith) v z
  field_simp at hz
  apply le_of_mul_le_mul_left _ (mul_pos ht hc')
  have ha := sub_nonneg.mpr hb
  linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ (β+c)*(1-β) by positivity),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ β*p+c by positivity)]

omit [CompleteSpace E] in
lemma Quad.ray_super (J : Quad A P p ℓ β) (ht : 0 < β) (hb : β ≤ 1)
    (hk : 0 ≤ k) (hl : -k ≤ ℓ) (hh : 1 ≤ p) (x v : E) (hv : P v = A x) :
    -(((β+k)*(1-β))/(β*(p-1+β+k)))*⟪A x,x⟫ ≤ ⟪A x,x-v⟫ := by
  let c := β*p+k
  let d := β*(p-1+β+k)
  have hp := zero_lt_one.trans_le hh
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d;have := sub_nonneg.mpr hh; positivity
  have hw := J.weight_bound hp ht hb hk hl v
  rw [hv] at hw
  have hu : d*⟪A v,v⟫ ≤ c*⟪A x,v⟫ := by unfold c d;linarith only [hw]
  have h := J.psd (c • x-d • v)
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,J.symmA v x] at h
  have h1 : d*⟪A x,v⟫ ≤ c*⟪A x,x⟫ := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [h,mul_le_mul_of_nonneg_left hu hd.le]
  rw [inner_sub_right,← neg_div,div_mul_eq_mul_div,div_le_iff₀ hd]
  unfold c d at h1
  linarith only [h1]

omit [CompleteSpace E] in
theorem Quad.bound_super (J : Quad A P p ℓ β) (hp : 0 < p) (ht : 0 < β) (hb : β ≤ 1)
    (hw : ℓ < β) (hk : 0 ≤ k) (hl : -k ≤ ℓ) (hh : 1 ≤ p)
    (h₁ : ((β+k)*(1-β))/(β*(p-1+β+k)) ≤ q) (h₂ : (β-ℓ)/(β-ℓ+p) ≤ q)
    (x y : E) (step : P (x-y) = A x) :
    ⟪A y,y⟫ ≤ q^2*⟪A x,x⟫ := by
  have hq : 0 < q := lt_of_lt_of_le
    (div_pos (sub_pos.mpr hw) (show 0 < β-ℓ+p by linarith)) h₂
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective (positive_injective ht J.prox) (A y)
  have up := (J.ray_upper hp hw ht (q • x+y) (q • (x-y)+v)
    (by rw [map_add,map_smul,hv,step,map_add,map_smul])).trans
    (mul_le_mul_of_nonneg_right h₂ (J.psd _))
  have low := (mul_le_mul_of_nonneg_right (neg_le_neg h₁) (J.psd (q • x-y))).trans
    (J.ray_super ht hb hk hl hh (q • x-y) (q • (x-y)-v)
      (by rw [map_sub,map_smul,hv,step,map_sub,map_smul]))
  have hsym : ⟪A x,v⟫ = ⟪A y,x⟫-⟪A y,y⟫ := by
    rw [← step,J.symmP,hv,inner_sub_right]
  rw [show q • x+y-(q • (x-y)+v) = q • y+y-v by module] at up
  rw [show q • x-y-(q • (x-y)-v) = q • y-y+v by module] at low
  simp only [map_add,map_sub,map_smul,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,hsym,J.symmA x y] at up low
  apply le_of_mul_le_mul_left _ hq
  linarith only [up,low]


omit [CompleteSpace E] in
theorem Quad.convex_exact (J : Quad A P p 0 β) (hp : 1 ≤ p) (ht : 0 < β) (hb : β ≤ 1)
    (x y : E) (step : P (x-y) = A x) :
    ⟪A y,y⟫ ≤ max ((1-β)/(p-(1-β))) (β/(β+p)) ^ 2*⟪A x,x⟫ := by
  refine J.bound_super (zero_lt_one.trans_le hp) ht hb ht le_rfl
    (show -(0:ℝ) ≤ 0 by norm_num) hp ?_ ?_ x y step
  · have he : (β+0)*(1-β)/(β*(p-1+β+0))=(1-β)/(p-(1-β)) := by
      rw [add_zero,add_zero,show p-(1-β)=p-1+β by ring]
      exact mul_div_mul_left _ _ ht.ne'
    rw [he]
    exact le_max_left _ _
  · rw [sub_zero]
    exact le_max_right _ _

#print axioms Quad.bound_super
#print axioms Quad.convex_exact
end PL01.Family.PG
