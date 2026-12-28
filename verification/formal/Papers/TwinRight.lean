import Papers.TwinDirection
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

lemma dot_late (h : p<q) (D : Mat N) :
    dot (lift D) (lift (exchange p)) q.val q.val=(coeff N q)⁻¹ := by
  rw [dot_fin,exchange_late h,ite_eq_left rfl,firstSum,sum_eq_zero,add_zero]
  intro j _
  split
  next e => rw [exchange_late h,ite_eq_right e.ne',mul_zero]
  rfl

lemma dot_late_zero (D : Mat N) (h : p<q) (he : j<q.val) :
    dot (lift D) (lift (exchange p)) j q.val=0 := by
  let v : Ix N := ⟨j,he.trans q.isLt⟩
  have hv : v<q := he
  change dot _ _ v.val q.val=0
  rw [dot_fin,exchange_late h,ite_eq_right hv.ne',firstSum,sum_eq_zero,add_zero]
  intro l _
  split
  next e => rw [exchange_late h,ite_eq_right (e.trans hv).ne',mul_zero]
  rfl

lemma late_gap (hq : p<q) (h : p.val≤l) (he : l+n+1=q.val) :
    residual (lift (base N)) (lift (exchange p)) l q.val=(n:ℝ) := by
  induction n generalizing l with
  | zero =>
    have e := delta_same (lift (base N)) (lift (exchange p)) l
    rw [Nat.add_zero] at he
    simpa only [he,Nat.cast_zero] using e
  | succ n ih =>
    have ht : l+1<q.val := by omega
    have hn : l+1<N := by omega
    let j : Ix N := ⟨l+1,by omega⟩
    have hd := dot_late (p:=p) (q:=j) (show p.val<l+1 by omega) (base N)
    rw [show coeff N j=1 from Core.inside hn,inv_one] at hd
    have e := delta_res (lift (base N)) (lift (exchange p)) l q.val
    rw [dot_late_zero _ hq ht,ih (l:=l+1) (by omega) (by omega)] at e
    change dot _ _ (l+1) (l+1)=1 at hd
    rw [hd] at e
    rw [Nat.cast_succ]
    linarith only [e]

lemma right_gap (h : p<q) : gap p.val (base N) (exchange p) q=(off p.val q.val:ℝ) :=
  late_gap h le_rfl (by have hv : p.val<q.val := h;unfold off;omega)

end PL01.Family.Coin.Fixed.Core.Star
