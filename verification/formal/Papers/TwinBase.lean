import Papers.CoveMiddle
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

structure EvenPair (p : Ix N) (i : ℕ) : Prop where
  width : N=2*p.val
  pred : p.val=i+1

namespace EvenPair
variable (D₀ : EvenPair p i)
include D₀

lemma len : 2≤N := by have := D₀.width;have := D₀.pred;omega
lemma pos : 0<p.val := by rw [D₀.pred];omega
lemma inside : p.val<N := by have := D₀.width;have := D₀.pred;omega
lemma prev : i<N := by have := D₀.inside;have := D₀.pred;omega
lemma top : coeff N p=1 := by
  rw [coeff,wt,ite_eq_right D₀.pos.ne',node,ite_eq_right D₀.inside.ne]

lemma count : 2*widthL p+1=weight N := by
  have h : widthL p=∑ j ∈ Finset.range p.val, wt N j := firstSum_eq p (wt N)
  have hn : (N:ℝ)=2*((i:ℝ)+1) := by exact_mod_cast (D₀.width.trans (by rw [D₀.pred]))
  rw [h,D₀.pred,Steps.past_sum D₀.prev,Steps.past,weight,hn]
  ring
lemma width_eq : Core.width N i=Core.width N p.val := by
  have e : (N:ℝ)=2*((i:ℝ)+1) := by exact_mod_cast (D₀.width.trans (by rw [D₀.pred]))
  rw [D₀.pred,Steps.width_delta (by have := D₀.inside;rw [D₀.pred] at this;exact this)]
  linarith
lemma cap_eq : widthB N i=widthB N p.val := by rw [widthB,widthB,D₀.width_eq]

lemma reverse_off (j : Ix N) : off i j.rev.val=off p.val j.val := by
  have := D₀.width
  have := D₀.pred
  rw [Fin.val_rev]
  unfold off
  omega
end EvenPair

lemma reverse_wt (N : ℕ) (j : Ix N) : coeff N j.rev=coeff N j := by
  unfold coeff wt node
  rw [Fin.val_rev]
  split_ifs <;> first | rfl | omega

lemma reverse_share (N : ℕ) (j : Ix N) : share N j.rev=share N j := by
  rw [share,share,reverse_wt]

lemma reverse_seed (N : ℕ) (j l : Ix N) : seed N j.rev l.rev=seed N j l := by
  by_cases h : j=l
  · subst l;simp [seed,Saddle.diag,reverse_share]
  have h' : j.rev≠l.rev := fun e => h (by simpa using congrArg Fin.rev e)
  simp [seed,Saddle.diag,h,h']

lemma EvenPair.reverse (D₀ : EvenPair p i) (j : Ix N) : origin N i j.rev=origin N p.val j := by
  rw [reference_gap D₀.prev,reference_gap D₀.inside,D₀.reverse_off]

end PL01.Family.Coin.Fixed.Core.Star
