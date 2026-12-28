import Family.Directions
/-! Putting every joining arc into a single collection of supporting directions. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Schedule
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {U V : Set E} {x y b e : E} {α c w d r h : ℝ} {l : List ℝ}

def fan (V : Set E) := {v : E | ‖v‖=1 ∧
  ∀ u : E, ∀ b : ℝ, 0 ≤ b → (∀ w ∈ V, b ≤ ⟪u,w⟫) → b ≤ ⟪u,v⟫}

lemma Patch.mem_fan (P : Patch α V b) (hx : x ∈ V) : x ∈ fan V :=
  ⟨P.unit x hx,fun _ _ _ h => h x hx⟩

lemma on_fan (h : Forward V x) : Forward (fan V) x :=
  fun _ hv => hv.2 _ 0 le_rfl h

structure Sector (κ : Param) (U : Set E) : Prop where
  unit : ∀ u ∈ U, ‖u‖=1
  pair : ∀ u ∈ U, ∀ v ∈ U, cone κ ≤ ⟪u,v⟫
  pos : ∀ u ∈ U, Forward U u

lemma Patch.sector (P : Patch (level κ) V b) : Sector κ (fan V) := by
  have hp (u : E) (hu : u ∈ fan V) (v : E) (hv : v ∈ fan V) :
      level κ ≤ ⟪u,v⟫ := by
    apply hv.2 u _ (level_nn κ)
    intro w hw
    rw [real_inner_comm]
    exact hu.2 w _ (level_nn κ) (P.pair w hw)
  exact ⟨fun _ h => h.1,fun _ h _ g => (level_cone κ).trans (hp _ h _ g),
    fun _ h _ g => (level_nn κ).trans (hp _ h _ g)⟩

lemma axes_of (hx : ‖x‖=1) (hy : ‖y‖=1) (he : ⟪x,y⟫=cos α) (hs : 0 < sin α) :
    ∃ D : Axes E, D.T 0=x ∧ D.T α=y := by
  let D : Axes E := {
    e := -x
    u := (sin α)⁻¹ • (y-cos α • x)
    en := by rw [norm_neg,hx]
    un := by
      have h := rotate_norm (G:=x) (U:=y) zero_lt_one hs (by rw [hx,hy];norm_num)
        (by rw [real_inner_comm,he,hx];ring)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),norm_sub_rev]
      rw [one_mul,one_mul,hx,mul_one] at h
      rw [h,inv_mul_cancel₀ hs.ne']
    eu := by
      rw [inner_neg_left,real_inner_smul_right,inner_sub_right,real_inner_smul_right,he,
         real_inner_self_eq_norm_sq,hx]
      ring }
  refine ⟨D,?_,?_⟩
  · simp [D,Axes.T]
  · change -cos α • (-x)+sin α • (sin α)⁻¹ • (y-cos α • x)=y
    rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    module

lemma sine_sum {t : ℝ} (ha : α < π/2) (ht : t ∈ Icc (0:ℝ) α) :
    0 ≤ sin t ∧ 0 ≤ sin (α-t) ∧ sin α ≤ sin (α-t)+sin t := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.2) (by linarith [ht.1,Real.pi_pos])
  refine ⟨hs,h,?_⟩
  have H := Real.sin_add (α-t) t
  rw [sub_add_cancel] at H
  linarith only [H,mul_le_mul_of_nonneg_right (Real.cos_le_one (α-t)) hs,
    mul_le_mul_of_nonneg_left (Real.cos_le_one t) h]

lemma sector_inside
    (C : Pattern κ d r) (hz : C.z=0) (D : Axes E)
    (hx : D.T 0 ∈ V) (hy : D.T (angle κ C.z C.v) ∈ V) :
    C.sector D ⊆ fan V := by
  rintro _ ⟨t,ht,rfl⟩
  rw [show arctan C.z=0 by rw [hz,arctan_zero]] at ht
  let a := angle κ C.z C.v
  have hs : 0 < sin a := Real.sin_pos_of_pos_of_lt_pi C.angle_pos (by
    unfold a;linarith only [C.angle',Real.pi_pos])
  have he : sin a • D.T t = sin (a-t) • D.T 0+sin t • D.T a := by
    rw [sin_sub,Axes.T,Axes.T,Axes.T,cos_zero,sin_zero]
    module
  obtain ⟨hp,hq,hr⟩ := sine_sum C.angle' ht
  refine ⟨D.Tnorm _,?_⟩
  intro u s hs' hh
  apply le_of_mul_le_mul_left _ hs
  rw [← real_inner_smul_right,he,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  exact (mul_le_mul_of_nonneg_right hr hs').trans (by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hh _ hx) hq)
      (mul_le_mul_of_nonneg_left (hh _ hy) hp))

lemma normal_sign (D : Axes E) (hs : 0 < sin α)
    (h : Forward U (D.T 0-cos α • D.T α)) (hv : y ∈ U) :
    ⟪D.N α,y⟫ ≤ 0 := by
  have hh := h y hv
  rw [Axes.T,Axes.T,cos_zero,sin_zero] at hh
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left] at hh
  apply le_of_mul_le_mul_left _ hs
  rw [Axes.N,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith only [hh,congrArg (fun t => t*⟪D.e,y⟫) (sin_sq_add_cos_sq α)]

#print axioms sector_inside
end PL01.Family.Schedule
