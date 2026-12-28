import Papers.AlderCross
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ h x y u s t c K J : ℝ}
universe e
open Interp
variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {P : E} {r : Profile N} {D H Y : Mat N}

variable {i j n : ℕ} {l : Ix N}
variable {m : Mix N}
namespace Duel
variable (w : Duel r m F X)
include w

lemma norm_nn : 0 ≤ 2*m.τ*‖m.arm r F‖ :=
  mul_nonneg (mul_nonneg (by norm_num) w.inputs.τ.le) (norm_nonneg _)
lemma moved (j : Ix N) :
    ‖positions F (m.plus r) j.val-positions F (m.minus r) j.val‖ ≤
      2*m.τ*‖m.arm r F‖*m.D j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases lt_trichotomy j r.p with hi|hi|hi
    · rw [w.prior hi,sub_self,norm_zero]
      exact mul_nonneg w.norm_nn (w.inputs.nonneg _)
    · subst j
      rw [w.difference,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos (by norm_num) w.inputs.τ)]
      exact le_mul_of_one_le_right w.norm_nn w.inputs.pivot
    have hpj : r.p.val < j.val := hi
    let i : Ix N := ⟨j.val-1,by omega⟩
    have he : j.val=i.val+1 := by unfold i;dsimp;omega
    have hs : i < j := by rw [Fin.lt_def];omega
    have h₁ := (contract w.law w.data.dp _ _).trans (ih i hs)
    have h₂ : ‖Fair.sumRow (vectors F (m.plus r)) (m.plus r) j-
        Fair.sumRow (vectors F (m.minus r)) (m.minus r) j‖ ≤
        2*m.τ*‖m.arm r F‖*m.rowCost j := by
      rw [Fair.sumRow,Fair.sumRow,←Finset.sum_sub_distrib,Mix.rowCost,Finset.mul_sum]
      apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum fun l _ => ?_
      split
      next hl =>
        have hh : ‖vectors F (m.plus r) l-vectors F (m.minus r) l‖ ≤
            2*m.τ*‖m.arm r F‖*m.D l :=
          (neg_lip _ _ _).trans (ih l hl)
        have hp : m.plus r j l=m.shared j l := by simp [Mix.plus,Mix.branch,hi.ne']
        have hm : m.minus r j l=m.shared j l := by simp [Mix.minus,Mix.branch,hi.ne']
        rw [hp,hm,←smul_sub,norm_smul,Real.norm_eq_abs,mul_left_comm (2*m.τ*‖m.arm r F‖)]
        exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
      simp
    rw [Fair.pos_next _ _ he,Fair.pos_next _ (m.minus r) he,add_sub_add_comm]
    apply (norm_add_le _ _).trans
    apply (add_le_add h₁ h₂).trans
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (w.inputs.cover i j hi he) w.norm_nn

lemma gradients (j : Ix N) :
    ‖Fair.deltaG F (m.plus r) (m.minus r) j‖ ≤ 2*m.τ*‖m.arm r F‖*m.D j :=
  (neg_lip _ _ _).trans (w.moved j)
end Duel

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
