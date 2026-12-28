import Papers.SubspaceStep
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

variable {one : Bool} {Z : Memory E}

lemma charge_joint (e : ℝ) {d : A → ℕ} {t z : A → ℝ} (hd : Measurable d)
    (ht : Measurable t) (hz : Measurable z) :
    Measurable (fun x => charge (d x) e (t x) (z x)) := by
  have he : (fun x => charge (d x) e (t x) (z x)) =
      fun x => if d x=0 then signPrice e (t x) (z x) else Sphere.price e (t x) (z x) := by
    funext x
    cases d x <;> simp [charge]
  rw [he]
  apply Measurable.ite (hd (measurableSet_singleton 0))
  · unfold signPrice
    exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  unfold Sphere.price;fun_prop

lemma fee_meas (e : ℝ) {Z : A → Memory E} {x : A → E} (hZ : Measurable Z)
    (hx : Measurable x) : Measurable (fun i => chargeAt e (Z i) (x i)) := by
  have ha := ray_meas.comp hZ.snd.fst
  exact charge_joint e ((Measurable.of_discrete (f:=fun d : ℕ => d-2)).comp hZ.fst)
    ((eval_meas hZ.snd.snd hx).norm.div hZ.snd.fst.norm)
    (ha.inner (dir_meas e hZ.snd.snd ha hx))

lemma update_meas (one : Bool) (e : ℝ) {Z : A → Memory E} {x : A → E} (hZ : Measurable Z)
    (hx : Measurable x) : Measurable (fun i => update one e (Z i) (x i)) := by
  have ha := ray_meas.comp hZ.snd.fst
  have hu := dir_meas e hZ.snd.snd ha hx
  have hb := ha.sub ((ha.inner (𝕜:=ℝ) hu).smul hu)
  have hP := drop_meas hZ.snd.snd hu
  have hv := pick_meas.comp (drop_meas hP (ray_meas.comp hb))
  have hc := remain_meas hb hv (fee_meas e hZ hx)
  have hd := (Measurable.of_discrete (f:=nextRank one)).comp hZ.fst
  have hm := announce_meas hb hv hc
  have hi := hZ.fst (show MeasurableSet {n : ℕ | one=true ∨ n≤2} from MeasurableSet.of_discrete)
  exact hd.prodMk ((hZ.snd.fst.norm.smul hc).prodMk (Measurable.ite hi hP (drop_meas hP hm)))

omit [MeasurableSpace E] [BorelSpace E] in
lemma state_residual (H : Sound g K Z) (hs : Z.2.1≠0)
    (hd : K.starProjection x=‖K.starProjection x‖ • u) :
    ‖K.starProjection (x+g)‖^2=‖Z.2.1‖^2*
      (1+(‖K.starProjection x‖/‖Z.2.1‖)^2+2*(‖K.starProjection x‖/‖Z.2.1‖)*⟪ray Z.2.1,u⟫) := by
  have hh := norm_ne_zero_iff.mpr hs
  rw [map_add,eq_starProjection_of_mem_orthogonal H.hidden H.known,norm_add_sq_real,
    real_inner_comm (Z.2.1)]
  have h : ⟪Z.2.1,K.starProjection x⟫=‖K.starProjection x‖*⟪Z.2.1,u⟫ :=
    (congrArg (fun y => ⟪Z.2.1,y⟫) hd).trans (real_inner_smul_right _ _ _)
  rw [h,ray,real_inner_smul_left]
  field_simp
  ring

omit [MeasurableSpace E] [BorelSpace E] in
lemma state_known (H : Sound g K Z) (hJ : J ≤ trim K u)
    (hc : strip u (ray Z.2.1)-a ∈ Jᗮ) :
    g-‖Z.2.1‖ • a ∈ Jᗮ := by
  have h0 := orthogonal_le (hJ.trans (trim_le K u)) H.known
  have h1 := orthogonal_le hJ (axis_excluded K u)
  have h2 := Jᗮ.add_mem hc (Jᗮ.smul_mem ⟪ray Z.2.1,u⟫ h1)
  rw [strip,sub_add_eq_add_sub,sub_add_cancel] at h2
  have h3 := Jᗮ.add_mem h0 (Jᗮ.smul_mem ‖Z.2.1‖ h2)
  rw [smul_sub,ray_restore] at h3
  convert h3 using 1
  abel

end PL01.Family.Relative.OneQuery.Haar.Many
