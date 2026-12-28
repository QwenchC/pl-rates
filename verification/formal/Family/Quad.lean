import Family.Crossing
/-! Finite-dimensional quadratic benchmark, allowing noncommuting Hessians. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- A is the total Hessian and P is βI plus the regularizer Hessian. -/
structure Quad (A P : E →ₗ[ℝ] E) (p ℓ β : ℝ) : Prop where
  symmA : ∀ u v, ⟪A u,v⟫ = ⟪A v,u⟫
  symmP : ∀ u v, ⟪P u,v⟫ = ⟪P v,u⟫
  psd : ∀ u, 0 ≤ ⟪A u,u⟫
  pl : ∀ u, p*⟪A u,u⟫ ≤ ‖A u‖^2
  prox : ∀ u, β*‖u‖^2 ≤ ⟪P u,u⟫
  hi : ∀ u, ⟪A u,u⟫+(β-1)*‖u‖^2 ≤ ⟪P u,u⟫
  lo : ∀ u, ⟪P u,u⟫ ≤ ⟪A u,u⟫+(β-ℓ)*‖u‖^2

variable {p ℓ β b q : ℝ} {A P : E →ₗ[ℝ] E}
omit [CompleteSpace E] in
lemma Quad.on_range (J : Quad A P p ℓ β) (hp : 0 < p) (z : E) :
    p*‖A z‖^2 ≤ ⟪A (A z),A z⟫ := by
  have h := J.psd (A z-p • z)
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    J.symmA (A z) z,real_inner_self_eq_norm_sq] at h
  linarith only [h,mul_le_mul_of_nonneg_left (J.pl z) hp.le]

omit [CompleteSpace E] in
lemma positive_injective (hb : 0 < b) (h : ∀ u, b*‖u‖^2 ≤ ⟪P u,u⟫) :
    Function.Injective P := by
  intro x y hxy
  have hh := h (x-y)
  rw [map_sub,hxy,sub_self,inner_zero_left] at hh
  by_contra hn
  exact (not_lt.mpr hh) (mul_pos hb (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))))

variable [FiniteDimensional ℝ E]

omit [CompleteSpace E] in
lemma Quad.prox_aux (J : Quad A P p ℓ β) (hp : 0 < p) (hb : 0 < b) (x : E) :
    ∃ z, (b+p)*(⟪A z,z⟫+b*‖x-z‖^2) ≤ b*⟪A x,x⟫ := by
  let R := A+b • LinearMap.id
  have h : Function.Injective R := by
    apply positive_injective hb
    intro u
    simp only [R,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    linarith [J.psd u]
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective h (b • x)
  have hx : x = z + b⁻¹ • A z := by
    have eq : A z = b • (x-z) := by
      rw [smul_sub,← eq_sub_iff_add_eq.mpr (show A z + b • z = b • x from hz)]
    rw [eq,inv_smul_smul₀ hb.ne',add_sub_cancel]
  refine ⟨z,?_⟩
  rw [hx,add_sub_cancel_left,map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    J.symmA (A z) z,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (J.pl z) hb.le,J.on_range hp z]

omit [CompleteSpace E] in
lemma Quad.ray_upper (J : Quad A P p ℓ β) (hp : 0 < p) (hb : ℓ < β)
    (ht : 0 < β) (x v : E) (hv : P v = A x) :
    ⟪A x,x-v⟫ ≤ ((β-ℓ)/(β-ℓ+p))*⟪A x,x⟫ := by
  obtain ⟨z,hz⟩ := J.prox_aux hp (sub_pos.mpr hb) x
  have h := (mul_nonneg ht.le (sq_nonneg ‖x-z-v‖)).trans (J.prox (x-z-v))
  rw [map_sub,inner_sub_left,inner_sub_right (𝕜 := ℝ) _ (x-z) v,inner_sub_right (𝕜 := ℝ) _ (x-z) v,J.symmP _ v,hv] at h
  have hl := J.lo (x-z)
  conv_rhs at hl => rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,J.symmA z x]
  rw [inner_sub_right]
  have h1 : ⟪A x,x⟫-⟪A x,v⟫ ≤ ⟪A z,z⟫+(β-ℓ)*‖x-z‖^2 := by
    rw [inner_sub_right (𝕜 := ℝ) (A x)] at h
    linarith only [h,hl]
  rw [div_mul_eq_mul_div,le_div_iff₀ (show 0 < β-ℓ+p by linarith),mul_comm]
  exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans hz

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Quad.ray_lower (J : Quad A P p ℓ β) (ht : 0 < β) (hb : β ≤ 1)
    (x v : E) (hv : P v = A x) :
    -((1-β)/β)*⟪A x,x⟫ ≤ ⟪A x,x-v⟫ := by
  have hl : β*⟪A v,v⟫ ≤ ⟪A x,v⟫ := by
    have h1 := J.prox v
    have h2 := J.hi v
    rw [hv] at h1 h2
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hb),mul_le_mul_of_nonneg_left h2 ht.le]
  have hu := J.psd (x-β • v)
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,J.symmA v x] at hu
  rw [inner_sub_right]
  field_simp
  linarith only [hu,mul_le_mul_of_nonneg_left hl ht.le]

omit [CompleteSpace E] in
theorem Quad.bound (J : Quad A P p ℓ β) (hp : 0 < p) (ht : 0 < β) (hb : β ≤ 1)
    (hw : ℓ < β) (h₁ : (1-β)/β ≤ q) (h₂ : (β-ℓ)/(β-ℓ+p) ≤ q)
    (x y : E) (step : P (x-y) = A x) :
    ⟪A y,y⟫ ≤ q^2*⟪A x,x⟫ := by
  have hq : 0 < q := lt_of_lt_of_le
    (div_pos (sub_pos.mpr hw) (show 0 < β-ℓ+p by linarith)) h₂
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective (positive_injective ht J.prox) (A y)
  have up := (J.ray_upper hp hw ht (q • x+y) (q • (x-y)+v)
    (by rw [map_add,map_smul,hv,step,map_add,map_smul])).trans
    (mul_le_mul_of_nonneg_right h₂ (J.psd _))
  have low := (mul_le_mul_of_nonneg_right (neg_le_neg h₁) (J.psd (q • x-y))).trans
    (J.ray_lower ht hb (q • x-y) (q • (x-y)-v)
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
theorem Crossing.quadratic (H : Crossing p ℓ β) (J : Quad A P p ℓ β)
    (x y : E) (step : P (x-y) = A x) :
    ⟪A y,y⟫ ≤ ((1-β)/β)^2*⟪A x,x⟫ :=
  J.bound H.hp (by linarith [H.hb]) H.hb'.le H.hlb le_rfl H.ratio.le _ _ step

end PL01.Family.PG
