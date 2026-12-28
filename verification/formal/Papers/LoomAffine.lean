import Papers.SpireIdentity
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

def lowerProd (X Y : Mat N) := ∑ p : Ix N, ∑ q : Ix N, if q<p then X p q*Y p q else 0
def changeD (f : Mat N → ℝ) (D : Mat N) : Mat N :=
  fun p q => f (D+bump p q)-f D
def Aff (f : Mat N → ℝ) := ∀ D X, f (D+X)-f D=lowerProd X (changeD f D)

variable {f g : Mat N → ℝ}

lemma Aff.entry (hp : q<p) : Aff (fun D : Mat N => D p q) := by
  intro D X
  rw [lowerProd,sum_eq_single_of_mem p (mem_univ _)]
  · rw [sum_eq_single_of_mem q (mem_univ _)]
    · simp [changeD,bump,hp]
    intro i _ hi
    simp [changeD,bump,Ne.symm hi]
  intro i _ hi
  apply sum_eq_zero
  intro j _
  simp [changeD,bump,Ne.symm hi]

lemma Aff.at_nat (hi : i≤N) (hj : j< i) : Aff (fun D : Mat N => lift D i j) := by
  simp only [lift_coe _ hi (hj.le.trans hi)]
  exact entry hj

lemma Aff.const (c : ℝ) : Aff (N:=N) (fun _ => c) := by simp [Aff,lowerProd,changeD]

lemma Aff.add (hf : Aff f) (hg : Aff g) : Aff (fun D => f D+g D) := by
  intro D X
  rw [show f (D+X)+g (D+X)-(f D+g D)=(f (D+X)-f D)+(g (D+X)-g D) by ring,
    hf D X,hg D X]
  simp only [lowerProd,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold changeD
  split <;> ring

lemma Aff.mul (c : ℝ) (hf : Aff f) : Aff (fun D => c*f D) := by
  intro D X
  rw [←mul_sub,hf D X]
  simp only [lowerProd,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold changeD
  split <;> ring

lemma Aff.sub (hf : Aff f) (hg : Aff g) : Aff (fun D => f D-g D) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.mul (-1))

lemma Aff.scale (hf : Aff f) (c : ℝ) : Aff (fun D => f D*c) := by
  simpa only [mul_comm c] using hf.mul c

lemma Aff.sum {ι : Type*} {f : ι → Mat N → ℝ} (J : Finset ι)
    (h : ∀ j∈J, Aff (f j)) : Aff (fun D => ∑ j∈J,f j D) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp only [sum_empty];exact const _
  | @insert i J hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih (fun _ hj => h _ (mem_insert_of_mem hj)))

end PL01.Family.Coin.Fixed.Core.Star
