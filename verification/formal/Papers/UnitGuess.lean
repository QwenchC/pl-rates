import Papers.SwitchRisk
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


section
omit [BorelSpace E] [MeasurableSpace E]

lemma init_sq (H : Admissible F 1 ℓ) (hf : F.f 0=1) : ‖F.g 0‖^2=2 := by
  rw [unit_energy H,hf,mul_one]

lemma unit_dir (H : Admissible F 1 ℓ) (hf : F.f 0=1) : ‖ray (F.g 0)‖=1 := by
  apply ray_unit
  intro h
  have hx := init_sq H hf
  rw [h] at hx;norm_num at hx

lemma travel (hu : ‖u‖=1) (ht : 0<τ) (he : 0≤e) (he' : e≤1)
    (hv : ‖v-F.g (τ • u)‖≤e*‖F.g (τ • u)‖) :
    ‖v-F.g 0‖ ≤ e*‖F.g 0‖+2*τ := by
  have h1 := F.lip (τ • u) 0
  rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hu,mul_one] at h1
  have h2 : ‖F.g (τ • u)‖ ≤ ‖F.g 0‖+τ := by
    linarith only [h1,norm_le_norm_sub_add (F.g (τ • u)) (F.g 0)]
  have h3 := dist_triangle v (F.g (τ • u)) (F.g 0)
  simp only [dist_eq_norm] at h3
  linarith only [h3,h1,hv,
    mul_le_mul_of_nonneg_left h2 he,mul_le_of_le_one_left ht.le he']

theorem guess_le (hd : finrank ℝ E=k+2) (hu : ‖u‖=1)
    (ht : 0<τ) (ht' : τ≤1) (he : 0≤e) (he' : e≤1) (hq : 2*e^2+23*τ≤2*q^2)
    (H : Admissible F 1 ℓ) (hf : F.f 0=1)
    (hv : ‖v-F.g (τ • u)‖≤e*‖F.g (τ • u)‖) :
    F.f (-guess k e τ u (F.f (τ • u)) v) ≤
      charge k q 0 ⟪ray (F.g 0),u⟫+2*τ := by
  apply (unit_zero H _).trans
  let a := (F.f (τ • u)-1)/τ
  have hg := init_sq H hf
  have h1 := quotient hu ht hf
  have ht2 : (a-⟪F.g 0,u⟫)^2 ≤ τ := by
    have h := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h
    unfold a
    nlinarith only [h,ht,ht']
  have ha : |⟪F.g 0,u⟫|≤2 := (abs_real_inner_le_norm _ _).trans
    (by rw [hu,mul_one];nlinarith only [hg])
  have hb : |‖strip u (F.g 0)‖^2-(2-a^2)|≤3*τ := by
    rw [strip_sq hu,hg,show 2-⟪F.g 0,u⟫^2-(2-a^2)=a^2-⟪F.g 0,u⟫^2 by ring,abs_sub_comm]
    exact square_shift ha ht ht' h1
  have hy := transverse hu hg ht ht' he' (travel hu ht he he' hv)
  have h2 := on_side hd hu (orthogonal hu _) (orthogonal hu _) ht hq hy hb (ray_relation hu hg)
  change ‖a • u+side k e τ (2-a^2) (strip u v)-F.g 0‖^2/2 ≤ _
  rw [split_loss hu (side_orth _ _ _ _ (orthogonal hu _))]
  linarith only [ht2,h2]

end

omit [BorelSpace E] [MeasurableSpace E] in
lemma mean_charge (ha : ‖x‖=1) (hu : ‖u‖=1) (hd : finrank ℝ E=k+2) (q : ℝ) :
    Integrable (fun T => charge k q 0 (Sphere.axis x u T)) (avg E) ∧
    (∫ T,charge k q 0 (Sphere.axis x u T) ∂avg E)=L (k+2) q := by
  refine ⟨?_,(integral_axis ha hu hd (charge_meas _ _ _)).trans (L_def _ _).symm⟩
  have h := charge_int k q 0
  rw [← law_eq ha hu hd] at h
  exact h.comp_measurable (axis_cont _ _).measurable

end PL01.Family.Relative.OneQuery.Haar.Many
