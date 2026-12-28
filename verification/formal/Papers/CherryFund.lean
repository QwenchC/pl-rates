import Papers.CherryCauchy
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ x y u s t : ℝ}
universe e
open Interp
variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {P : E} {r : Profile N} {D H Y : Mat N}

variable {i j n : ℕ} {l : Ix N}
variable {m : Mix N}
variable {b : Bonus N}

namespace Duel
variable (w : Duel r m F X)
include w
lemma sameSum (b : Bonus N) :
    b.sum r (record F (m.minus r))=b.sum r (record F (m.plus r)) := by
  unfold Bonus.sum firstSum
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  next hi =>
    dsimp only
    rw [gram_record,gram_record,w.pair hi]
  rfl

lemma initial (h : b.Good r m) :
    b.a 0*2/(1+r.δ^2) ≤ b.sum r (record F (m.plus r)) := by
  have hj : (0:Ix N) < r.p := w.data.p_pos
  have ha : b.a 0*2/(1+r.δ^2) ≤ b.a 0*record F (m.plus r) 0 0 := by
    have he : vectors F (m.plus r) 0= -F.g 0 := by
      rw [Fair.grad_eq]
      change -F.g (Core.run _ _ 0)=_
      rw [start_run]
    rw [gram_record,he,real_inner_self_eq_norm_sq,norm_neg,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (h.diag _ hj).le
    have ht := w.law.law.2.1 0
    have hs : 2*(r.δ^2/(1+r.δ^2))*F.f 0=2/(1+r.δ^2) := by
      rw [show 2*(r.δ^2/(1+r.δ^2))*F.f 0=2*(r.δ^2*F.f 0)/(1+r.δ^2) by ring,w.law.norm,mul_one]
    rwa [hs] at ht
  let f := fun i => if i < r.p then b.a i*record F (m.plus r) i i else 0
  have hf (i : Ix N) (_ : i ∈ Finset.univ) : 0 ≤ f i := by
    unfold f
    split
    next hi => exact h.nonnegative _ _ i hi
    exact le_rfl
  have he := Finset.single_le_sum hf (Finset.mem_univ (0:Ix N))
  exact ha.trans (by simpa only [f,ite_eq_left hj] using! he)

lemma bonus (b : Bonus N) :
    linear (b.target r m 1) (record F (m.plus r))+
    linear (b.target r m (-1)) (record F (m.minus r))=
      2*b.e*m.τ*b.sum r (record F (m.plus r))-
      b.e*(m.τ*(m.cross r F (m.plus r)+m.cross r F (m.minus r)))+
      b.ρ*(m.τ*⟪m.diff r F,m.arm r F⟫) := by
  rw [b.read,b.read,w.sameSum,w.arm]
  simp only [Mix.diff,Fair.deltaG,Mix.arm,inner_sub_left]
  ring

lemma arm_bound :
    -(2*m.w r F) ≤ m.τ*⟪m.diff r F,m.arm r F⟫ := by
  have h := (neg_le_abs ⟪m.diff r F,m.arm r F⟫).trans
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right w.diff_norm (norm_nonneg _)))
  unfold Mix.w
  linarith only [mul_le_mul_of_nonneg_left h w.inputs.τ.le]
end Duel

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
