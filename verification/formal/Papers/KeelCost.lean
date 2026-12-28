import Papers.KeelBook
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}
variable {R : Schedule N}

open Oracle Oracle.Ill.Batch
variable {C D₁ : Steps.Sheet E R.δ} {M₀ : Alg E}

variable {U : Row N}
omit [FiniteDimensional ℝ E] in section

lemma sliced {f : ℕ → ℝ} {g : Row N} (hp : p.val=n+1)
    (h : ∀ j : Ix N, j<p → f j.val=g j) :
    (∑ j∈Finset.range (n+1),f j)=firstSum p g := by
  rw [←hp,←firstSum_eq,firstSum,firstSum]
  exact Finset.sum_congr rfl fun j _ => by split <;> first | exact h _ ‹_› | rfl

lemma inner_row (hp : p.val=n+1) (R : Schedule N) (Z : Mat N) (G : Ix N → E) (x : E)
    (U : Row N) :
    ⟪x,input R Z G n p U⟫ =
      R.δ*(⟪x,tipAt (R.plan Z) G n⟫+firstSum p (fun j => detail R p U j*⟪x,G j⟫)) := by
  simp only [input,real_inner_smul_right,inner_add_right,inner_sum]
  congr 2
  apply sliced hp
  intro j _
  rw [spread_eq,show Fin.ofNat (N+1) j.val=j by ext;simp [Fin.ofNat,Nat.mod_eq_of_lt j.isLt]]

lemma inside_row (hp : p.val=n+1) (h : Models (R.mat Z') H (n+1))
    (hZ : Z' p=U) (hg : ∀ j≤ n,spread H j=spread G j) (hq : q<p) :
    ⟪spread H (n+1), G q⟫=matrix R.B p q-forceWt R.η p*U q/coeff N q := by
  have h₁ : q.val≤ n := by have h₂ : q.val<p.val := hq;omega
  rw [←spread_eq G q,←hg q.val h₁,←h _ le_rfl _ (by omega),←hp,lift_val,
    Schedule.mat,build_entry hq,hZ]

lemma resisting (hp : p.val=n+1) (h : Models (R.mat Z') H (n+1))
    (hZ : Z' p=U) (hg : ∀ j≤ n,spread H j=spread G j) (Z : Mat N) (a : ℝ) :
    ⟪spread H (n+1),input R Z G n p (a • U)⟫ -
    ⟪spread H (n+1),input R Z G n p U⟫=R.δ*((a-1)*resist R.B R.η p U) := by
  rw [inner_row hp,inner_row hp,←mul_sub,add_sub_add_left_eq_sub]
  congr 1
  rw [resist,firstSum,firstSum,firstSum,←Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  next he =>
    simp only [detail,Pi.smul_apply,smul_eq_mul,inside_row hp h hZ hg he]
    ring
  ring
end

end PL01.Family.Coin.Fixed.Core.Star.Play
