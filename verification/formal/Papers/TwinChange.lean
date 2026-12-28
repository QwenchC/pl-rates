import Papers.TwinMass
import Papers.TwinRise
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {R : Couple N p.val} {S : Device N i}

variable {ι : Type*} {L : Filter ι} {X : ι → RunSpace N} {h : ι → ℝ}

lemma tally_cont (p : Ix N) : Continuous (fun Z => tally Z p) := by unfold tally firstSum;fun_prop

lemma tally_shift (B : Slot N) (Z : Mat N) (p : Ix N) (t η : ℝ) :
    tally (perturb B (adjust p η Z) t) p=tally (table B) p+t*tally Z p := by
  rw [tally,tally,tally,firstSum,firstSum,firstSum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [perturb_entry]
  split
  · simp [adjust]
  ring

lemma change_eq (B : Slot N) (Z : Mat N) (p : Ix N) (t η : ℝ) :
    difference p (answer B (adjust p η Z) (wind p η Z) t) (perturb B (adjust p η Z) t)=
      difference p (matrix B) (table B)+t*tally Z p-
      (Saddle.mass (answer B (adjust p η Z) (wind p η Z) t)-Saddle.mass (matrix B))*
        rowCost p (table B) (matrix B) := by
  rw [difference,difference,tally_shift,rowCost,diagonal_reply,rowCost]
  ring

namespace Approach
variable (I : Approach L X h Z a b)
include I

lemma rowcost_lim (D : EvenPair p i) (K : Couple N p.val) :
    Tendsto (fun j => rowCost p (K.scheme (X j).1.1) (K.mat (X j).1.1)) L (𝓝 (2*weight N)) := by
  have he := (K.cost_deriv p D.top).continuousAt.tendsto.comp I.small
  rw [K.table0,K.matrix0,Couple.cost_origin p D.top] at he
  exact he

lemma moved (D : EvenPair p i) (K : Couple N p.val) (hz : triangular Z) (η : ℝ) :
    Tendsto (fun j =>
      difference p (data K.toGerm p.val p η (X j)).2.1
        (perturb (K.block (X j).1.1) (adjust p η (X j).2) (X j).1.2)/h j) L
      (𝓝 (a*EvenPair.tilt N p.val+b*tally Z p)) := by
  have h₁ := I.first.mul ((D.difference_lim K).comp I.right)
  have h₂ := I.second.mul ((tally_cont p).continuousAt.tendsto.comp
    (show Tendsto (fun j => (X j).2) L (𝓝 Z) from continuousAt_snd.tendsto.comp I.point))
  have h₃ := (I.mass_shift K hz p η D.inside.le).mul (I.rowcost_lim D K)
  have h₄ := (h₁.add h₂).sub h₃
  rw [zero_mul,sub_zero] at h₄
  refine h₄.congr' ?_
  filter_upwards [I.nz,I.positive] with j hj ht
  simp only [Function.comp_apply,data,reply,panel,Couple.mat,Couple.scheme,change_eq]
  generalize (X j).1.1=d at *
  field_simp

end Approach

end PL01.Family.Coin.Fixed.Core.Star
