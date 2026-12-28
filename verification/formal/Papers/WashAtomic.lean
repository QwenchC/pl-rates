import Papers.WashSeeds
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ω R ν p r b : ℝ} {F : Smooth E} {f : Arena E q ε ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

open Oracle Coin.Finite
variable [MeasurableSpace E] [BorelSpace E]
variable {j : ℕ}

def Rule.asAlg (M : Rule E) : Alg E
  | [] => M.first
  | [u] => M.follow u
  | u :: v :: _ => M.last (u,v)

omit [BorelSpace E] in
theorem forget (h : r ∈ atomRisks E p j) : r ∈ Coin.Finite.risks E p j 2 := by
  obtain ⟨hr,M,c,_,hc,he,h⟩ := h
  exact ⟨hr,fun i => (M i).asAlg,c,hc,he,h⟩

omit [BorelSpace E] in
lemma dirac_mix (h : r ∈ atomRisks E p j) : r ∈ allRisks E p := by
  obtain ⟨hr,M,c,hM,hc,he,h⟩ := h
  let μ := Measure.sum (fun i => ENNReal.ofReal (c i) • Measure.dirac i)
  refine ⟨hr,Fin j,inferInstance,μ,M,⟨?_⟩,⟨measurable_of_countable _,
    measurable_from_prod_countable_right fun i => (hM i).follow,
    measurable_from_prod_countable_right fun i => (hM i).last⟩,?_⟩
  · simp only [μ,Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,
      measure_univ,smul_eq_mul,mul_one,tsum_fintype,←ENNReal.ofReal_sum_of_nonneg
        (fun i _ => hc i),he,ENNReal.ofReal_one]
  intro F hF h₀
  simp only [μ,lintegral_sum_measure,lintegral_smul_measure,lintegral_dirac,tsum_fintype,
    Rule.goal,smul_eq_mul,←ENNReal.ofReal_mul (hc _)]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (hc i) (hF.2.2.1 (Set.mem_range_self ((M i).direct F))))]
  exact ENNReal.ofReal_le_ofReal (h F hF h₀)

omit [BorelSpace E] in
lemma constant (hj : 0 < j) : 1 ∈ atomRisks E p j := by
  let i : Fin j := ⟨0,hj⟩
  refine ⟨zero_le_one,fun _ => ⟨0,fun _ => 0,fun _ => 0⟩,fun l => if i=l then 1 else 0,
    fun _ => ⟨measurable_const,measurable_const⟩,fun l => by dsimp; split <;> norm_num,
    by simp,?_⟩
  intro F _ hF
  simp [Rule.direct,hF]

end PL01.Family.Coin.Trails.Arc.Shield
