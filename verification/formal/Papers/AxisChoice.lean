import Papers.MeasurableAxis
/-! An off-plane query has zero projection. Choose an axis for which the whole
transverse error is allowed even when the residual space has dimension two. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}

open Submodule Sphere
variable {u v x y b w g : E} {F : Smooth E} {τ z c q : ℝ}

variable {K H J : Submodule ℝ E} {T S : Rot E}

open scoped Classical
variable {a s l : E} {t : ℝ}


def dir (e : ℝ) (P : Proj E) (a x : E) :=
  if P x=0 then √(1-e^2) • a+e • pick (dropAxis P a) else ray (P x)

lemma dir_meas (e : ℝ) {P : A → Proj E} {a x : A → E}
    (hP : Measurable P) (ha : Measurable a) (hx : Measurable x) :
    Measurable (fun i => dir e (P i) (a i) (x i)) :=
  Measurable.ite ((eval_meas hP hx) (measurableSet_singleton _))
    ((measurable_const.smul ha).add (measurable_const.smul (pick_meas.comp (drop_meas hP ha))))
    (ray_meas.comp (eval_meas hP hx))

lemma dir_init (he : 0≤e) (he' : e≤1) (hd : 2≤finrank ℝ K)
    (ha : a ∈ K) (hn : ‖a‖=1) (hx : K.starProjection x=0) :
    let u := dir e K.starProjection a x
    u ∈ K ∧ ‖u‖=1 ∧ ⟪a,u⟫=√(1-e^2) := by
  obtain ⟨hy,ho,hu⟩ := extra_axis ha hn hd
  dsimp only
  rw [dir,ite_eq_left hx]
  refine ⟨K.add_mem (K.smul_mem _ ha) (K.smul_mem _ hy),?_,?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm,ho,
      norm_smul,norm_smul,hn,hu,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs,
      sq_sqrt (by nlinarith)]
    ring
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,
    real_inner_comm,ho]
  ring

lemma dir_ok (he : 0≤e) (he' : e≤1) (hd : 2≤finrank ℝ K)
    (ha : a ∈ K) (hn : ‖a‖=1) (x : E) :
    let u := dir e K.starProjection a x
    u ∈ K ∧ ‖u‖=1 ∧ K.starProjection x=‖K.starProjection x‖ • u := by
  dsimp only
  by_cases hx : K.starProjection x=0
  · have h := dir_init he he' hd ha hn hx
    exact ⟨h.1,h.2.1,by rw [hx,norm_zero,zero_smul]⟩
  rw [dir,ite_eq_right hx]
  exact ⟨K.smul_mem _ (K.starProjection_apply_mem _),ray_unit hx,(ray_restore _).symm⟩

lemma dir_orbit (S : free K) (hx : K.starProjection x≠0) (e : ℝ) (a : E) :
    dir e K.starProjection a (act (S:Rot E) x)=act (S:Rot E) (ray (K.starProjection x)) := by
  rw [dir,comm_proj,ite_eq_right ((map_ne_zero_iff _ (act (S:Rot E)).injective).mpr hx),
    ray,LinearIsometryEquiv.norm_map,ray,map_smul]

omit [MeasurableSpace E] [BorelSpace E] in
lemma projected_orthogonal (hx : K.starProjection x=‖K.starProjection x‖ • u) :
    x ∈ (trim K u)ᗮ := by
  have h := orthogonal_le (trim_le K u) (sub_starProjection_mem_orthogonal (K:=K) x)
  rw [hx] at h
  simpa using (trim K u)ᗮ.add_mem h ((trim K u)ᗮ.smul_mem ‖K.starProjection x‖ (axis_excluded K u))

end PL01.Family.Relative.OneQuery.Haar.Many
