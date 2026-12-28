import Papers.WashValues
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ω R ν p r b : ℝ} {F : Smooth E} {f : Arena E q ε ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

open Seeds Oracle
variable [MeasurableSpace E] [BorelSpace E]
variable {c : Core} {z : Recipe}

def single (q : Plan) (i c b : ℝ) : Rule E :=
  ⟨0,fun u => (1+i) • (-u.2),fun w => q.blend (-w.1.2) (c • (-w.1.2)+b • (-w.2.2))⟩

lemma single_ok (q : Plan) (i c b : ℝ) : Regular (E:=E) (single q i c b) := by
  constructor <;> simp only [single,Plan.blend] <;> fun_prop

theorem three_ok (w : Accepted z c) (hp : p=z.η^3/(1+z.η^3)) :
    z.plan.value ∈ atomRisks E p 3 := by
  let t := z.plan
  refine ⟨w.nn,![single t t.h t.c₀ t.b₀,single t t.d t.c₁ t.bf,single t t.a t.c₁ t.bf],
    ![1-t.π',t.π'-t.β,t.β],?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> exact single_ok _ _ _ _
  · intro i
    fin_cases i
    · exact w.good.weights.1
    · exact w.good.weights.2.1
    · exact w.good.βp
  · simp [Fin.sum_univ_succ]
  · intro F h h₀
    simpa only [Fin.sum_univ_succ,Fin.succ_zero_eq_one,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc,
      Plan.expect,Plan.mean,t] using! w.output hp h h₀

theorem two_ok (w : Accepted z c) (hp : p=z.η^3/(1+z.η^3)) (h : z.plan.β=0) :
    z.plan.value ∈ atomRisks E p 2 := by
  let t := z.plan
  refine ⟨w.nn,![single t t.h t.c₀ t.b₀,single t t.d t.c₁ t.bf],
    ![1-t.π',t.π'],?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> exact single_ok _ _ _ _
  · intro i
    fin_cases i
    · exact w.good.weights.1
    · exact w.good.βp.trans w.good.β
  · simp [Fin.sum_univ_two]
  · intro F hF h₀
    simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      Plan.expect,Plan.mean,t,h,sub_zero,zero_mul,add_zero] using! w.output hp hF h₀

end PL01.Family.Coin.Trails.Arc.Shield
