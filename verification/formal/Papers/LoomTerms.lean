import Papers.LoomAffine
import Papers.LoomEliminate
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

lemma aff_dot (M : Mat N) (hi : i≤N) (j : ℕ) :
    Aff (fun D : Mat N => dot (lift D) (lift M) i j) := by
  unfold dot
  exact (Aff.const _).add (Aff.sum (f:=fun l (D : Mat N) => lift D i l*lift M j l) _
    fun l hl => (Aff.at_nat hi (mem_range.mp hl)).scale _)

lemma aff_debit (M : Mat N) (hk : k≤N) :
    Aff (fun D : Mat N => debit (lift D) (lift M) k) := by
  unfold debit
  exact (Aff.const _).add (Aff.sum (f:=fun l (D : Mat N) => dot (lift D) (lift M) (l+1) (l+1)) _
    fun l hl => aff_dot _ (Nat.le_trans (mem_range.mp hl) hk) _)

lemma aff_mark (M : Mat N) (hk : k≤N) (j : ℕ) :
    Aff (fun D : Mat N => mark (lift D) (lift M) k j) := by
  unfold mark
  exact (Aff.const _).add (Aff.sum (f:=fun l (D : Mat N) => dot (lift D) (lift M) (l+1) j) _
    fun l hl => aff_dot _ (Nat.le_trans (mem_range.mp hl) hk) _)

lemma aff_gap (M : Mat N) (hk : k≤N) (p : Ix N) :
    Aff (fun D : Mat N => gap k D M p) := by
  have hp := Nat.le_of_lt_succ p.isLt
  exact (((aff_debit M hp).sub (aff_debit M hk)).add (aff_mark M hk p.val)).sub (aff_mark M hp p.val)

lemma aff_tariff (M : Mat N) (hk : k≤N) (δ m : ℝ) (A : Jet (Ix N)) :
    Aff (fun D : Mat N => tariff k δ m A D M) := by
  have h := Aff.sum (f:=fun i D => theta A i*gap k D M i) Finset.univ
    (fun i _ => (aff_gap M hk i).mul _)
  exact (((aff_debit M hk).mul (δ^2)).add
    (((h.mul δ).add (Aff.const (Saddle.charge M A/2))).mul
      (A.t/Saddle.total A.first))).mul (2*m^2)

lemma aff_score (M : Mat N) (hn : 0<N) : Aff (fun D : Mat N => meanLoss D M) := by
  simp only [meanLoss,score_eq hn]
  exact (aff_debit M le_rfl).sub (Aff.const _)

lemma entry_change (hn : 0<N) (hq : q<p) (D M : Mat N) :
    meanLoss (D+bump p q) M-meanLoss D M=M p q := by
  have h := Nat.le_of_lt_succ p.isLt
  rw [meanLoss,meanLoss,score_eq hn,score_eq hn,cost_change _ _ hq le_rfl,hit,ite_eq_left h]
  ring

def column (k : ℕ) (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) (M : Mat N) : Mat N :=
  fun p q => M p q-mult B*taxD k δ (Saddle.total B.1) A (table B) M p q

lemma Point.increment (K : Point k δ B A) (hk : k<N) (hs : symm M) (V : Mat N) :
    remainder k δ B A (table B+V) M=lowerProd V (column k δ B A M) := by
  have hn : 0<N := by omega
  have h : Aff (fun D : Mat N => remainder k δ B A D M) :=
    (aff_score M hn).sub ((aff_tariff M hk.le δ (Saddle.total B.1) A).mul _)
  have e := h (table B) V
  dsimp only at e
  rw [K.remainder_zero hk.le hs,sub_zero] at e
  rw [e,lowerProd,lowerProd]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  split
  next hq =>
    simp only [changeD,remainder,column,taxD]
    linear_combination V p q*entry_change hn hq (table B) M
  rfl

lemma Point.free_table (K : Point k δ B A) (hk : k<N) (D : Mat N) :
    meanLoss D (matrix B)=mult B*tariff k δ (Saddle.total B.1) A D (matrix B) := by
  have e := K.increment hk K.price.shape (D-table B)
  rw [add_sub_cancel,lowerProd] at e
  refine sub_eq_zero.mp (e.trans ?_)
  apply sum_eq_zero
  intro p _
  apply sum_eq_zero
  intro q _
  split
  next h =>
    rw [column,←K.station h,sub_self,mul_zero]
  rfl

end PL01.Family.Coin.Fixed.Core.Star
