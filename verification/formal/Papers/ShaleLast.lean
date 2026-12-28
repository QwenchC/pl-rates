import Papers.ShaleReflect
open Real Set Filter MeasureTheory Module Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Hidden
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many _root_.PL01.Family.Lift
variable {i j l n k d : ℕ} {p b c t r s ε δ γ α τ ν : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K H L : Submodule ℝ E} {x y z w u v : E} {G : Smooth E}
variable {F : Smooth Base} {A B : Base} {J : Base →ₗᵢ[ℝ] E}
open Trails.Arc.Shield

namespace Design
variable (D : Design E p ε r) {T S : Rot E}
variable [MeasurableSpace E] [BorelSpace E]
  {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] {μ : Measure Ω}

variable (hv : PL01.Family.Valid p 0) (h : Room ε δ ν)
include hv h

lemma second (P : Tree E Ω 1) (a : Ω) (T : Rot E)
    (hx : narrow D.emb ν x) (hd : finrank ℝ (lock (D.emb D.A) x)=k+2) :
    ENNReal.ofReal (r-48*ν)≤ meanFree (lock (D.emb D.A) x) (D.cost δ P a true) T+
      4*allowance (ν/2) k := by
  cases P with
  | query q hq P =>
  cases P with
  | finish f hf =>
  let K := lock (D.emb D.A) x
  have ht : ENNReal.ofReal (r-48*ν)≤1 :=
    ENNReal.ofReal_le_one.mpr ((sub_le_self _ (mul_nonneg (by norm_num) h.n.le)).trans D.low)
  let g := D.cost δ (.query q hq (.finish f hf)) a true
  have hm : Measurable g := D.measured _ _ _ _
  rw [←add_zero (meanFree _ _ _)]
  apply reveal_step D.emb h.n ht hm T K (act T (q a)) hd
  intro R hy
  let y := act (R:Rot E) (act T (q a))
  let B := D.U (D.axial y)
  let L := after K y (D.emb B)
  have he : y∈Lᗮ := after_x _ _ _
  have hr : D.respond δ true y∈Lᗮ := by
    rw [D.at_next h hx hy]
    exact Lᗮ.sub_mem he (after_y _ _ _)
  refine ⟨L,after_le _ _ _,he,fun U => ?_⟩
  rw [add_zero]
  let S := (R:Rot E)*U*T
  have h₁ : act S (q a)=y := rot_query T R _ U
  have h₂ : ∀ z∈Lᗮ,r-48*ν≤D.full.f z := fun _ hz =>
    value_low D.h (D.rule _).2 hx hy h.n.le h.cut hz
  have h₃ : meanFree L g S =
      meanFree L (D.cost δ (.finish f hf) (a,D.full.f y,(act S).symm (D.respond δ true y)) true) S :=
    lintegral_congr (fun V => D.record _ q hq a true h₁ he hr V)
  rw [h₃]
  exact D.hidden _ hv h₂ _ _ _ _
end Design

end PL01.Family.Coin.Noise.OracleGame.Hidden
