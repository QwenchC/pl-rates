import Papers.FlintPenalty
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

namespace Duo
variable (U : Duo T q δ L β τ F X D H)
include U

lemma before :
    -(2*joint K₀ δ F D H+penalty N L τ (weight F D p)) ≤
      ⟪deltaG F D H p,vectors F H p⟫ := by
  obtain ⟨i,h⟩ := Nat.exists_eq_succ_of_ne_zero U.earlier.ne'
  have h₀ := first_support F (positions F D p.val) (positions F H p.val) (positions F D i)
  have he : tip F (positions F H p.val)-tip F (positions F D i)=
      (1-τ) • arm K₀ δ F D+β • drift K₀ δ q F D+vectors F H p := by
    change positions F H p.val+vectors F H p-tip F (positions F D i)=_
    rw [U.support_past h,add_assoc,add_sub_cancel_left]
  rw [he,show negGrad F (positions F H p.val)-negGrad F (positions F D p.val)=
    -deltaG F D H p by rw [deltaG,neg_sub];rfl,inner_neg_left,inner_add_right,
    inner_add_right,real_inner_smul_right,real_inner_smul_right] at h₀
  have hi : i<N := by have := K₀.hk;omega
  have h₁ : fee F (positions F D i) (positions F D p.val)≤2*space K₀ δ F D := by
    conv_lhs => rw [h]
    exact U.toPlay.previous D hi
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr U.small) U.side
  have h₃ : β*⟪deltaG F D H p,drift K₀ δ q F D⟫≤penalty N L τ (weight F D p) :=
    ((mul_le_mul_of_nonneg_left (le_abs_self _) U.down.le).trans (mul_le_mul_of_nonneg_right U.order (abs_nonneg _))).trans (U.charge_both p _ U.drift_le)
  rw [joint]
  linarith only [h₀,h₁,h₂,h₃,U.fees (positions F D i) (positions F H p.val),
    U.fees (positions F H p.val) (positions F D p.val),U.toPlay.nonneg H]

lemma arm_eq : sumRow (vectors F H) (K₀.scheme δ) p=arm K₀ δ F D := by
  unfold arm sumRow
  refine sum_congr rfl fun j _ => ?_
  split
  next h => rw [U.pair h]
  rfl

omit U in
lemma inner_cross (F : Smooth E) (Y D : Mat N) (p q : Ix N) :
    crossing D p q (record F Y)=
      ⟪vectors F Y p-vectors F Y q,sumRow (vectors F Y) D p⟫ := by
  rw [crossing,firstSum,sumRow,inner_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · rw [real_inner_smul_right,inner_sub_left,(gram_record F Y) p i,(gram_record F Y) q i]
  rw [inner_zero_right]

lemma after :
    2*τ*crossing (K₀.scheme δ) p q (record F H)+⟪deltaG F D H p,vectors F H p⟫-
      ⟪deltaG F D H p,vectors F H q⟫≤2*joint K₀ δ F D H+2*penalty N L τ (weight F D p) := by
  have h₀ := next_support F (positions F H p.val) (positions F D p.val) (positions F H q.val)
  rw [U.difference,inner_add_right,real_inner_smul_right,
    real_inner_comm (deltaG F D H p),inner_sub_right] at h₀
  have h₁ : fee F (positions F H p.val) (positions F H q.val)≤2*space K₀ δ F H := by
    rw [U.data.nextIndex];exact U.toPlay.previous H K₀.hk
  rw [inner_cross,U.arm_eq,joint,grad_eq,grad_eq]
  linarith only [h₀,h₁,U.fees (positions F D p.val) (positions F H q.val),
    U.fees (positions F H p.val) (positions F D p.val),U.short,U.toPlay.nonneg D]

end Duo

end PL01.Family.Coin.Fixed.Core.Star.Fair
