import Papers.SeedBill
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

lemma move (m : Model q.D F) (g : Good q) (x y : E) :
    fee F x y ≤ ‖x-y‖^2/4 ∧
      ‖x+negGrad F x-(y+negGrad F y)‖ ≤ ‖x-y‖ := by
  have hi := m.fees g.hp y x
  have hz := sq_nonneg ‖(x-y)+(2:ℝ) • (negGrad F x-negGrad F y)‖
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    real_inner_smul_right] at hz
  have he : fee F x y+fee F y x =
      -⟪x-y,negGrad F x-negGrad F y⟫-‖negGrad F x-negGrad F y‖^2 := by
    rw [real_inner_comm (negGrad F x-negGrad F y) (x-y),←real_inner_self_eq_norm_sq]
    simp only [fee,inner_sub_left,inner_add_right,inner_sub_right]
    ring
  constructor
  · linarith only [hi,he,hz]
  · rw [add_sub_add_comm]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real]
    linarith only [hi,he,m.fees g.hp x y,sq_nonneg ‖negGrad F x-negGrad F y‖]

lemma gap_at_probe (m : Model q.D F) (g : Good q) (ht : negGrad F (q.siteT A)=B+P)
    (hb : negGrad F (q.siteB A)=B) :
    fee F (q.siteR A) (q.siteB A)-extra q F A ≤
      ‖q.siteR A-q.siteT A‖^2/4+‖P‖*‖q.siteR A-q.siteT A‖ := by
  let v := q.siteR A+negGrad F (q.siteR A)-(q.siteT A+negGrad F (q.siteT A))
  have h : fee F (q.siteR A) (q.siteB A)-extra q F A =
      fee F (q.siteR A) (q.siteT A)-⟪P,v⟫ := by
    simp only [v,extra,fee,ht,hb,inner_add_left,inner_sub_right]
    ring
  have w := move m g (q.siteR A) (q.siteT A)
  have he := (neg_le_abs ⟪P,v⟫).trans (abs_real_inner_le_norm P v)
  rw [h]
  rw [sub_eq_add_neg]
  exact add_le_add w.1 (he.trans (mul_le_mul_of_nonneg_left w.2 (norm_nonneg _)))

end Coin.Seeds
end PL01.Family
