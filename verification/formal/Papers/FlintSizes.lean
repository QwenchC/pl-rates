import Papers.FlintDuo
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}
variable {K₀ : Couple N p.val} {T : Tail K₀}
universe u₁
open Interp
variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {Z : E}

omit [CompleteSpace E] in
lemma vector_norm (G : Ix N → E) (a : Mat N) (p : Ix N) (h : ∀ i,|a p i|≤L) :
    ‖sumRow G a p‖≤L*firstSum p (fun i => ‖G i‖) := by
  rw [sumRow,firstSum,mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  split
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)
  simp

lemma weight_nn (F : Smooth E) (D : Mat N) (p : Ix N) : 0≤weight F D p :=
  first_sum_nn fun _ _ => norm_nonneg _

namespace Duo
variable (U : Duo T q δ L β τ F X D H)
include U

lemma arm_le : ‖arm K₀ δ F D‖≤L*weight F D p :=
  vector_norm _ _ _ (U.data.coeff _)

lemma drift_le : ‖drift K₀ δ q F D‖≤L*weight F D p :=
  vector_norm _ _ _ (U.data.coefH _)

lemma first : 1≤‖vectors F D 0‖ := by
  have h := U.law.law.2.1 0
  have hh := U.law.norm
  have hd := U.data.dt
  have hm : δ^2≤1 := pow_le_one₀ hd.le U.data.lim
  have he : 1≤2*(δ^2/(1+δ^2))*F.f 0 := by
    rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hm,hh]
  rw [grad_eq,positions,Fin.val_zero,start_run,negGrad,norm_neg]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [one_pow]
  exact he.trans h

lemma weight_ge : 1≤weight F D p := by
  have hh := U.earlier
  have hp : (0:Ix N)<p := hh
  have he := single_le_sum (s:=Finset.univ)
    (f:=fun i => if i<p then ‖vectors F D i‖ else 0)
    (fun i _ => by split;exact norm_nonneg _;exact le_rfl) (mem_univ 0)
  rw [ite_eq_left hp] at he
  exact U.first.trans he

lemma favor_ge : weight F D p^2≤L^2*favor K₀ p q δ (record F D) := by
  let g := fun i => if i<p then ‖vectors F D i‖ else 0
  have he : (∑ i,g i)^2≤(N+1:ℝ)*∑ i,g i^2 := by
    simpa [Ix] using (show (∑ i,g i)^2≤((Finset.univ : Finset (Ix N)).card:ℝ)*∑ i,g i^2 from sq_sum_le_card_mul_sum_sq)
  have hf : ∑ i,g i^2≤L*favor K₀ p q δ (record F D) := by
    rw [favor,mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold g
    split
    next h =>
      rw [(gram_record F D) i i,real_inner_self_eq_norm_sq]
      linarith only [mul_le_mul_of_nonneg_right (U.data.positive i h) (sq_nonneg ‖vectors F D i‖)]
    simp
  change (∑ i,g i)^2≤_
  have h₃ := mul_le_mul_of_nonneg_right U.data.card
    (show 0≤∑ i,g i^2 from sum_nonneg fun i _ => sq_nonneg _)
  linarith only [he,h₃,mul_le_mul_of_nonneg_left hf U.data.lp.le]
end Duo

end PL01.Family.Coin.Fixed.Core.Star.Fair
