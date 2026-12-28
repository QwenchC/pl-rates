import Papers.ShaleLast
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
    (hc : ∀ n≥k,allowance (ν/2) n≤ENNReal.ofReal (ν^2/7))
    (hd : finrank ℝ E=k+4)
include hv h hc hd

abbrev μE (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :=
  Relative.OneQuery.Haar.avg E

lemma first_cost (P : Tree E Ω 2) (a : Ω) :
    ENNReal.ofReal (r-48*ν)≤
      (∫⁻ T,D.cost δ P a false T ∂(μE E))+4*ENNReal.ofReal (ν^2/7)+4*allowance (ν/2) (k+2) := by
  cases P with
  | query q hq P =>
  let g := D.cost δ (.query q hq P) a false
  have hm : Measurable g := D.measured _ _ _ _
  have ht : ENNReal.ofReal (r-48*ν)≤1 :=
    ENNReal.ofReal_le_one.mpr ((sub_le_self _ (mul_nonneg (by norm_num) h.n.le)).trans D.low)
  rw [add_assoc]
  apply unconditional_plus hm
  intro T
  rw [←add_assoc]
  have hf : finrank ℝ (⊤:Submodule ℝ E)=(k+2)+2 := by rw [finrank_top,hd]
  apply reveal_step D.emb h.n ht hm T ⊤ (act T (q a)) hf
  intro R hx
  let x := act (R:Rot E) (act T (q a))
  have he : (⊤:Submodule ℝ E).starProjection x=x :=
    starProjection_eq_self_iff.mpr Submodule.mem_top
  rw [he] at hx
  let L := lock (D.emb D.A) x
  have hj : x∈Lᗮ := lock_y _ _
  have hr : D.respond δ false x∈Lᗮ := by
    rw [D.at_first h hx]
    exact Lᗮ.sub_mem hj (lock_x _ _)
  obtain ⟨l,hl,hL⟩ : ∃ l≥k,finrank ℝ L=l+2 := by
    have e : finrank ℝ E≤finrank ℝ L+2 := rank_lock _ _
    exact ⟨finrank ℝ L-2,by omega,by omega⟩
  refine ⟨L,le_top,hj,fun U => ?_⟩
  let S := (R:Rot E)*U*T
  have h₁ : act S (q a)=x := rot_query T R _ U
  have h₃ : meanFree L g S =
      meanFree L (D.cost δ P (a,D.full.f x,(act S).symm (D.respond δ false x)) true) S :=
    lintegral_congr (fun Z => D.record _ q hq a false h₁ hj hr Z)
  rw [h₃]
  exact (D.second hv h _ _ S hx hL).trans (add_le_add le_rfl (mul_le_mul_right (hc l hl) _))
end Design

end PL01.Family.Coin.Noise.OracleGame.Hidden
