import Papers.TwinBase
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

def exchange (p : Ix N) : Mat N := fun a b =>
  if a=b then
    if a=p then -4*widthL p else if a<p then -(coeff N a)⁻¹ else (coeff N a)⁻¹
  else if (a=p ∧ b<p) ∨ (b=p ∧ a<p) then 2 else 0

lemma exchange_symm (p : Ix N) : symm (exchange p) := by
  intro a b
  by_cases h : a=b
  · rw [h]
  rw [exchange,exchange,ite_eq_right h,ite_eq_right (Ne.symm h)]
  simp only [or_comm]

@[simp] lemma exchange_mid (p : Ix N) : exchange p p p= -4*widthL p := by simp [exchange]
lemma exchange_row (h : q<p) : exchange p p q=2 := by simp [exchange,h,h.ne']
lemma exchange_early (h : q<p) (u : Ix N) :
    exchange p q u = (if u=q then -(coeff N q)⁻¹ else 0)+(if u=p then 2 else 0) := by
  by_cases e : u=q
  · subst u;simp [exchange,h,h.ne]
  simp [exchange,h,h.ne,e,Ne.symm e]

lemma exchange_late (h : p<q) (u : Ix N) :
    exchange p q u=if q=u then (coeff N q)⁻¹ else 0 := by
  simp [exchange,h.ne',not_lt_of_ge h.le]

lemma sum_central (p : Ix N) :
    firstSum p (fun j => coeff N j*exchange p p j)=2*widthL p := by
  rw [widthL,firstSum,firstSum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split
  next h => rw [exchange_row h,mul_comm]
  rw [mul_zero]

lemma dot_middle (p : Ix N) (h : coeff N p=1) :
    dot (lift (base N)) (lift (exchange p)) p.val p.val=0 := by
  rw [dot_fin,exchange_mid]
  have he : firstSum p (fun j => base N p j*exchange p p j)=2*firstSum p (fun j => coeff N j*exchange p p j) := by
    rw [firstSum,firstSum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [base,h]
    split <;> ring
  rw [he,sum_central]
  ring

lemma dot_before (h : q<p) (hc : coeff N p=1) :
    dot (lift (base N)) (lift (exchange p)) p.val q.val=0 := by
  rw [dot_fin,exchange_symm p q p,exchange_row h,firstSum,sum_eq_single_of_mem q (mem_univ _)]
  · rw [ite_eq_left h,base,hc,exchange_early h,ite_eq_left rfl,ite_eq_right h.ne]
    have := coeff_pos q
    field_simp
    ring
  intro l _ hl
  split
  next e => simp [exchange_early h,hl,e.ne]
  rfl

end PL01.Family.Coin.Fixed.Core.Star
