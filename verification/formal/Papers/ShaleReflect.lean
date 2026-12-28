import Papers.ShaleReveal
open Real Set Filter MeasureTheory Module Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Hidden
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many _root_.PL01.Family.Lift
variable {i j l n k d : ℕ} {p b c t r s h ε δ γ α τ ν : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K H L : Submodule ℝ E} {x y z w u v : E} {G : Smooth E}
variable {F : Smooth Base} {A B : Base} {J : Base →ₗᵢ[ℝ] E}
open Trails.Arc.Shield

namespace Design
variable (D : Design E p ε r) {T S : Rot E}

lemma flip (K : Submodule ℝ E) (hv : PL01.Family.Valid p 0)
    (hg : ∀ w∈Kᗮ,b≤D.full.f w) :
    ∃ R : free K,∀ z : E, 2*b≤D.full.f z+D.full.f (act (R:Rot E) z) := by
  let R := Kᗮ.reflection
  have hh : pack R∈free K := fun z hz => by
    rw [act_pack];exact reflection_mem_subspace_eq_self hz
  refine ⟨⟨_,hh⟩,fun z => ?_⟩
  let a := Kᗮ.starProjection z
  have h₁ := D.lower hv a z
  have h₂ := D.lower hv a (R z)
  change 2*b≤D.full.f z+D.full.f (act (pack R) z)
  have he : R z-a= -(z-a) := by
    unfold R a
    rw [Submodule.reflection_apply,two_smul]
    abel
  rw [act_pack]
  rw [he,inner_neg_right] at h₂
  linarith only [h₁,h₂,hg a (proj_mem _ _)]
variable [MeasurableSpace E] [BorelSpace E]
  {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] {μ : Measure Ω}

lemma hidden (K : Submodule ℝ E) (hv : PL01.Family.Valid p 0)
    (hg : ∀ w∈Kᗮ,b≤D.full.f w)
    (f : Ω → E) (hf : Measurable f) (a : Ω) (T : Rot E) :
    ENNReal.ofReal b≤ meanFree K (D.cost δ (.finish f hf) a true) T := by
  obtain ⟨L,hL⟩ := D.flip K hv hg
  have hm := (D.measured δ (.finish f hf) a true).comp
    ((show Measurable (fun R : free K => (R:Rot E)) from measurable_subtype_coe).mul_const T)
  rw [←add_zero (meanFree _ _ _)]
  apply average_pair hm L
  intro S
  let x := act ((S:Rot E)*T) (f a)
  change 2*ENNReal.ofReal b ≤ ENNReal.ofReal ((D.rotated ((S:Rot E)*T)).f (f a))+
    ENNReal.ofReal ((D.rotated (((L*S:free K):Rot E)*T)).f (f a))+2*0
  rw [mul_zero,add_zero,rotated_f,rotated_f,Subgroup.coe_mul,mul_assoc,act_mul (L:Rot E),
    ← ENNReal.ofReal_add (D.nn hv _) (D.nn hv _),← ENNReal.ofReal_ofNat (n:=2),
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (hL x)
end Design

end PL01.Family.Coin.Noise.OracleGame.Hidden
