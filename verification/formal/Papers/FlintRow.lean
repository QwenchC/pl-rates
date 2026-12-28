import Papers.FlintCross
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

def bill (K : Couple N p.val) (δ : ℝ) (M : Mat N) := lowerProd (row p (K.scheme δ))
    (column p.val δ (K.block δ) (K.row δ) M)

lemma row_eq (p : Ix N) (D Y : Mat N) :
    lowerProd (row p D) Y=∑ j : Ix N, if j<p then D p j*Y p j else 0 := by
  unfold lowerProd
  rw [sum_eq_single p]
  · simp [row]
  · intro i _ hi
    simp [row,hi]
  simp

lemma combine (D H M : Mat N) (s t : ℝ) :
    lowerProd (s • D+t • H) M=s*lowerProd D M+t*lowerProd H M := by
  simp only [lowerProd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> ring

namespace Duo
variable (U : Duo T q δ L β τ F X D H)
include U

lemma keep_links {i : Ix N} (hi : i<p) :
    links (record F D) (K₀.row δ) p i=links (record F H) (K₀.row δ) p i := by
  rw [links,links]
  refine sum_congr rfl fun j _ => ?_
  split
  next hj => rw [(gram_record F D) j i,(gram_record F H) j i,U.pair hi,U.pair hj]
  rfl

lemma at_row {i : Ix N} (hi : i<p) :
    column p.val δ (K₀.block δ) (K₀.row δ) (record F D) p i-
    column p.val δ (K₀.block δ) (K₀.row δ) (record F H) p i=
    K₀.diagMass p δ*⟪deltaG F D H p,vectors F D i⟫ := by
  rw [column_form K₀.hk.le hi,column_form K₀.hk.le hi,
    early_impact le_rfl,early_impact le_rfl,U.keep_links hi,
    (gram_record F D) p i,(gram_record F H) p i,U.pair hi,deltaG,inner_sub_left,
    Couple.diagMass,hit,ite_eq_left le_rfl]
  ring

lemma change_bill :
    bill K₀ δ (record F D)-bill K₀ δ (record F H)=K₀.diagMass p δ*⟪deltaG F D H p,arm K₀ δ F D⟫ := by
  rw [bill,bill,row_eq,row_eq,arm,sumRow,inner_sum,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  split
  next hj => rw [←mul_sub,U.at_row hj,real_inner_smul_right];ring
  simp

lemma bill_loss :
    -(L*penalty N L τ (weight F D p))≤τ*(bill K₀ δ (record F D)-bill K₀ δ (record F H)) := by
  rw [U.change_bill,mul_left_comm]
  have h := mul_le_mul U.data.cost (U.charge_both p _ U.arm_le)
    (mul_nonneg U.pos.le (abs_nonneg _)) U.data.lp.le
  rw [←abs_of_pos U.pos] at h
  rw [←abs_mul,←abs_mul,abs_of_pos U.pos] at h
  exact (abs_le.mp h).1
end Duo

end PL01.Family.Coin.Fixed.Core.Star.Fair
