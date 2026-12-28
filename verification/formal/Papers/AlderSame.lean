import Papers.AlderMix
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

omit w in
lemma same (hi : l ≠ r.p) : (m.plus r) l=(m.minus r) l := by
  funext a
  simp only [Mix.plus,Mix.minus,Mix.branch,ite_eq_right hi]

lemma prior (hi : i < r.p.val) :
    positions F (m.plus r) i=positions F (m.minus r) i := by
  induction i using Nat.strong_induction_on with
  | h l ih =>
    cases l with
    | zero => exact (start_run F _).trans (start_run F _).symm
    | succ i =>
      let j : Ix N := ⟨i+1,(hi.trans w.data.dual.index).trans (Nat.lt_succ_self _)⟩
      have hj : j.val=i+1 := rfl
      have hs : j < r.p := hi
      have he := same (m:=m) hs.ne
      change positions F (m.plus r) j.val=positions F (m.minus r) j.val
      rw [Fair.pos_next _ _ hj,Fair.pos_next _ (m.minus r) hj,ih i (by omega) (by omega)]
      congr 1
      unfold Fair.sumRow
      refine Finset.sum_congr rfl fun a _ => ?_
      split
      next h =>
        have h₁ : a.val ≤ i := Nat.le_of_lt_succ h
        rw [he,Fair.grad_eq,Fair.grad_eq,ih a.val (by omega) (by omega)]
      rfl

lemma pair (hi : l < r.p) :
    vectors F (m.plus r) l=vectors F (m.minus r) l := by
  rw [Fair.grad_eq,Fair.grad_eq,w.prior hi]

lemma arm : Fair.sumRow (vectors F (m.minus r)) m.orig r.p=m.arm r F := by
  unfold Mix.arm Fair.sumRow
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  next h => rw [w.pair h]
  rfl

omit w in
lemma placement (s : ℝ) (hi : r.p.val=i+1) :
    positions F (m.branch r s) r.p.val=tip F (positions F (m.branch r s) i)+
      (m.c+s) • Fair.sumRow (vectors F (m.branch r s)) m.orig r.p := by
  rw [Fair.pos_next _ _ hi]
  congr 1
  unfold Fair.sumRow
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split
  · rw [show m.branch r s r.p a=(m.c+s)*m.orig r.p a by simp [Mix.branch],mul_smul]
  rw [smul_zero]

lemma minus_pos (hi : r.p.val=i+1) :
    positions F (m.minus r) r.p.val=tip F (positions F (m.plus r) i)+(m.c-m.τ) • m.arm r F := by
  have he := placement (F:=F) (m:=m) (-m.τ) hi
  rw [←Mix.minus,←w.prior (show i < r.p.val by omega),w.arm,←sub_eq_add_neg] at he
  exact he

lemma difference :
    positions F (m.plus r) r.p.val-positions F (m.minus r) r.p.val=(2*m.τ) • m.arm r F := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero w.data.p_pos.ne'
  have he := placement (F:=F) (m:=m) m.τ hi
  rw [←Mix.plus] at he
  rw [he,w.minus_pos hi,Mix.arm]
  module
end Duel

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
