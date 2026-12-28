import Papers.LoomKeep
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}

def changeMark (D V M P : Mat N) (t : ℝ) (i j : ℕ) :=
  mark (lift (D+t • V)) (lift P) i j+mark (lift V) (lift M) i j-mark (lift (0 : Mat N)) (lift M) i j

def changeGap (k : ℕ) (B : Slot N) (V O : Mat N) (t : ℝ) : Row N := fun j =>
  changeMark (table B) V (matrix B) (strain B V O t) t k j.val-
    changeMark (table B) V (matrix B) (strain B V O t) t j.val j.val

lemma lift_slide (D V : Mat N) (t : ℝ) (i j : ℕ) :
    lift (D+t • V) i j=lift D i j+t*lift V i j := rfl

lemma dot_slide (D V M P : Mat N) (t : ℝ) (i j : ℕ) :
    dot (lift (D+t • V)) (lift (M+t • P)) i j=dot (lift D) (lift M) i j+
      t*(dot (lift (D+t • V)) (lift P) i j+dot (lift V) (lift M) i j-
        dot (lift (0 : Mat N)) (lift M) i j) := by
  have he (l) : lift (0 : Mat N) i l=0 := rfl
  simp only [dot,lift_slide,he,zero_mul,sum_const_zero,add_zero]
  simp only [add_mul,mul_add,mul_sub,sum_add_distrib,mul_sum]
  ring_nf

lemma mark_slide (D V M P : Mat N) (t : ℝ) (i j : ℕ) :
    mark (lift (D+t • V)) (lift (M+t • P)) i j =
      mark (lift D) (lift M) i j+t*changeMark D V M P t i j := by
  simp only [changeMark,mark,dot_slide,lift_slide,sum_add_distrib,sum_sub_distrib,←mul_sum]
  ring

lemma gap_slide (hk : k≤N) (B : Slot N) (V O : Mat N) (t : ℝ) :
    gap k (perturb B V t) (answer B V O t)=gap k (table B) (matrix B)+t • changeGap k B V O t := by
  funext i
  have e (j : ℕ) (h : j≤N) := debit_reply B V O t h
  unfold debitAt at e
  simp only [gap,residual,e k hk,e i.val (Nat.le_of_lt_succ i.isLt),Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [answer,perturb,mark_slide,mark_slide,changeGap]
  ring

end PL01.Family.Coin.Fixed.Core.Star
