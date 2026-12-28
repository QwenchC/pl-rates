import Papers.WashFee
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ω R ν p r b : ℝ} {F : Smooth E} {f : Arena E q ε ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

open Sphere
lemma ray_act (T : Rot E) (X : E) : ray (act T X)=act T (ray X) := by
  rw [ray,ray,map_smul,LinearIsometryEquiv.norm_map]
lemma fee_expr (ν : ℝ) (J X : E) (T : Rot E) :
    fee ν J (act T X)=ENNReal.ofReal (18/ν^2)*square ⟪ray J,act T (ray X)⟫ := by
  rw [fee,ray_act]

lemma fee_meas (ν : ℝ) (J X : E) : Measurable (fun S : Rot E => fee ν J (act S X)) := by
  simp only [fee_expr]
  exact measurable_const.mul (meas_square.comp (continuous_const.inner (cont_orbit _)).measurable)

lemma fee_all (ν : ℝ) (J X : E) (hd : finrank ℝ E=k+2) :
    ∫⁻ S : Rot E,fee ν J (act S X) ∂(Relative.OneQuery.Haar.avg E) ≤ allowance ν k := by
  by_cases hj : J=0
  · simp [hj,fee,ray,square]
  by_cases hx : X=0
  · simp [hx,fee,ray,square]
  simp only [fee_expr,allowance]
  have hm : Measurable (fun S : Rot E => square ⟪ray J,act S (ray X)⟫) :=
    meas_square.comp (axis_cont _ _).measurable
  rw [lintegral_const_mul _ hm,←coords_sq,←law_eq (ray_unit hj) (ray_unit hx) hd,
    lintegral_map meas_square (axis_cont _ _).measurable]
  exact le_rfl

lemma fee_free (ν : ℝ) (hj : J ∈ K) (hx : X ∈ K) (hd : finrank ℝ K=k+2) :
    ∫⁻ S : free K,fee ν J (act (S:Rot E) X) ∂law (free K) ≤ allowance ν k := by
  by_cases hj' : J=0
  · simp [hj',fee,ray,square]
  by_cases hx' : X=0
  · simp [hx',fee,ray,square]
  have hm : Measurable (fun S : free K => square ⟪ray J,act (S:Rot E) (ray X)⟫) :=
    meas_square.comp ((axis_cont _ _).measurable.comp measurable_subtype_coe)
  simp only [fee_expr,allowance]
  rw [lintegral_const_mul _ hm,←coords_sq,free_coord (x:=ray J) (u:=ray X) (K.smul_mem ‖J‖⁻¹ hj) (ray_unit hj')
    (K.smul_mem ‖X‖⁻¹ hx) (ray_unit hx') hd meas_square]

end PL01.Family.Coin.Trails.Arc.Shield
