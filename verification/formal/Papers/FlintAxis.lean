import Papers.FlintSolve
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

namespace Window
variable (W : Window T q δ L)
include W

lemma reduce_two (f : Ix N → ℝ) :
    ∑ i,weights K₀ δ i*f i=weights K₀ δ p*f p+weights K₀ δ q*f q := by
  have he : ∑ i∈group N p.val,weights K₀ δ i*f i=∑ i,weights K₀ δ i*f i :=
    sum_subset (subset_univ _) fun i _ hi => by rw [weights,W.arc.good.axis.reg.absent hi,zero_mul]
  rw [←he,group_eq W.nextIndex,sum_pair W.lt.ne]

lemma weight_bound :
    |weightI (K₀.mat δ) (group N p.val)*(T.start δ).t|≤1+2*L := by
  have h := W.arc.good.axis
  have hw : weightI (K₀.mat δ) (group N p.val)=weights K₀ δ p+weights K₀ δ q := by
    simpa only [mul_one,weightI,Saddle.total,weights] using W.reduce_two (fun _ => 1)
  have hv : weightI (K₀.mat δ) (group N p.val)≤2*L := by
    linarith only [hw,(abs_le.mp (W.high p)).2,(abs_le.mp (W.high q)).2]
  have hm (t : ℝ) : |t| ≤ 1+t^2 := by nlinarith [sq_abs t,sq_nonneg (|t|-1/2)]
  have hd := h.dn
  rw [Saddle.denom] at hd
  rw [abs_mul,abs_of_pos h.wt]
  linarith only [mul_le_mul_of_nonneg_left (hm (T.start δ).t) h.wt.le,hd,hv]

lemma denom_bound : |Saddle.denom (K₀.mat δ) (group N p.val) (T.start δ).t|≤1 := by
  rw [abs_of_pos W.arc.good.axis.dn,Saddle.denom]
  exact sub_le_self _ (mul_nonneg W.arc.good.axis.wt.le (sq_nonneg _))

lemma weights_eq :
    weights K₀ δ=(weightI (K₀.mat δ) (group N p.val)*(T.start δ).t) • (T.start δ).v+
      Saddle.denom (K₀.mat δ) (group N p.val) (T.start δ).t • T.slope δ := by
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Tail.slope,aimed,weights]
  rw [mul_div_cancel₀ _ W.arc.good.axis.dn.ne']
  ring
end Window

end PL01.Family.Coin.Fixed.Core.Star.Fair
