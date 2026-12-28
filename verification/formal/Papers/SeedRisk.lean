import Papers.SeedAccepted
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Seeds
open Oracle
variable {q : Plan} {F : Smooth E} {A B P H C U V X : E}

open Coin.Finite
variable {p : ℝ} {c : Core} {z : Recipe}

theorem Accepted.three_risk (w : Accepted z c) (hp : p=z.η^3/(1+z.η^3)) :
    z.plan.value ∈ risks E p 3 2 := by
  let k := z.plan
  refine ⟨w.nn,![k.L₀,k.L₁,k.L₂],![1-k.π',k.π'-k.β,k.β],?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact w.good.weights.1
    · exact w.good.weights.2.1
    · exact w.good.βp
  · simp [Fin.sum_univ_succ]
  · intro F h h₀
    simpa only [Fin.sum_univ_succ,Fin.succ_zero_eq_one,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc,
      Plan.expect,Plan.mean,k] using w.output hp h h₀

theorem Accepted.two_risk (w : Accepted z c) (hp : p=z.η^3/(1+z.η^3)) (h : z.plan.β=0) :
    z.plan.value ∈ risks E p 2 2 := by
  let k := z.plan
  refine ⟨w.nn,![k.L₀,k.L₁],![1-k.π',k.π'],?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact w.good.weights.1
    · exact w.good.βp.trans w.good.β
  · simp [Fin.sum_univ_two]
  · intro F hF h₀
    simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      Plan.expect,Plan.mean,k,h,sub_zero,zero_mul,add_zero] using w.output hp hF h₀

lemma risk_bound {u : ℝ} {j : ℕ} (h : ∀ d, u ∈ risks (Space d) p j 2) :
    finiteValue p j 2 ≤ u := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨d,rfl⟩
  exact csInf_le (risks_bdd _) (h d)

lemma Accepted.three_upper (w : Accepted z c) (hp : p=z.η^3/(1+z.η^3)) :
    finiteValue p 3 2 ≤ 1-2*W z.a^2*z.η^3+z.η^5*z.top :=
  (risk_bound fun _ => w.three_risk hp).trans_eq (w.safe.value w.good)

lemma Accepted.two_upper (w : Accepted z c) (hp : p=z.η^3/(1+z.η^3)) (h : z.plan.β=0) :
    finiteValue p 2 2 ≤ 1-2*W z.a^2*z.η^3+z.η^5*z.top :=
  (risk_bound fun _ => w.two_risk hp h).trans_eq (w.safe.value w.good)

end Coin.Seeds
end PL01.Family
