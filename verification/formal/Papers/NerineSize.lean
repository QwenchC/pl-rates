import Papers.NerineShifts
import Papers.NerinePrice
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Oracle
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n i : ℕ} {q : Plan}
variable [CompleteSpace E] {F : Smooth E} {A B P H C U V X : E}

omit [CompleteSpace E] in
lemma right_sub (q : Plan) (A B P H T : E) :
    q.right A (B+(P+H))-q.right A (B+(P+T))=q.bf • (H-T) := by
  unfold Plan.right
  module

namespace Sample
variable (r : Sample q F n A B P H U V X)
include r
lemma size (g : Ready q) (m : Model q.D F) : ‖q.mix U V X‖ ≤ 4*‖A‖ := by
  have h₀ : ‖U‖ ≤ 4*‖A‖ := by
    rw [←r.u]
    have h := next_bound m g (i:=1+q.h) r.b g.b₀ g.c₀.1 g.c₀.2
    rw [Plan.left]
    linarith only [h,r.long g m,norm_nonneg A]
  have h₁ : ‖V‖ ≤ 3.5*‖A‖ := by
    rw [←r.v,Plan.right]
    have h := next_bound m g (i:=1+q.d) r.t g.bf g.c₁.1 g.c₁.2
    have hh := (along m g (d:=q.d) ⟨g.d.1,by linarith only [g.d.2,g.a.2]⟩ r.a).1
    rw [←Plan.siteT,r.t] at hh
    linarith only [h,hh]
  have h₂ : ‖X‖ ≤ 4*‖A‖ := by
    have hw := ng_lip F (q.right A (B+(P+H))) (q.right A (B+P))
    have hd := right_sub q A B P H 0
    rw [add_zero,sub_zero] at hd
    rw [r.x,r.v,hd,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ q.bf by linarith only [g.bf.1])] at hw
    linarith only [hw,h₁,r.mean_size g,norm_le_norm_sub_add X V,norm_nonneg A,
      mul_le_mul_of_nonneg_right g.bf.2 (norm_nonneg H),
      mul_le_mul_of_nonneg_right g.width (norm_nonneg A)]
  have h : ‖q.mix U V X‖ ≤ q.mean ‖U‖ ‖V‖ ‖X‖ := by
    unfold Plan.mix Plan.mean
    apply (norm_add_le _ _).trans
    apply le_trans (add_le_add (norm_add_le _ _) le_rfl)
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg g.weights.1,
      abs_of_nonneg g.weights.2.1,abs_of_nonneg g.βp]
    exact le_rfl
  apply h.trans
  apply (g.mean_le h₀ (show ‖V‖ ≤ 4*‖A‖ by linarith only [h₁,norm_nonneg A]) h₂).trans_eq
  unfold Plan.mean
  ring
end Sample

end PL01.Family.Coin.Seeds.Interval
