import Papers.SpireUpper
import Papers.GramAlign
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

def debt (R : Mat N) (i : Ix N) := ∑ j,|R i j|
def Dominates (M : Mat N) := ∀ i,debt (M-seed N) i<(share N i)⁻¹
def Positive (M : Mat N) := (Matrix.of M).PosDef
def Formed (M : Mat N) := ∃ U : Ix N → EuclideanSpace ℝ (Ix N),Gram M U

lemma symmetric_seed (N : ℕ) : Saddle.symm (seed N) := by
  rw [←matrix_initial]
  exact matrix_symm _ _

lemma local_dominance (hn : 0<N) : ∀ᶠ M : Mat N in 𝓝 (seed N),Dominates M := by
  unfold Dominates
  rw [eventually_all]
  intro i
  have h : Continuous (fun M : Mat N => debt (M-seed N) i) := by unfold debt;fun_prop
  exact h.continuousAt.eventually (gt_mem_nhds (by
    simp [debt,inv_pos.mpr (share_pos hn i)]))

lemma form_debt (h : Saddle.symm R) (U : Row N) :
    -(∑ i,U i^2*debt R i)≤form R U U := by
  have hk (i j) : -(|R i j| *U i^2 + |R j i| *U j^2)≤2*(U i*(R i j*U j)) := by
    rw [h j i]
    have hp := abs_nonneg (R i j)
    have he := (abs_le.mp (le_refl |R i j|))
    rcases le_total 0 (U i*U j) with ht|ht
    · linarith only [mul_nonneg hp (sq_nonneg (U i-U j)),mul_le_mul_of_nonneg_right he.1 ht]
    linarith only [mul_nonneg hp (sq_nonneg (U i+U j)),mul_le_mul_of_nonpos_right he.2 ht]
  have e := sum_le_sum (s:=Finset.univ) fun i _ =>
    sum_le_sum (s:=Finset.univ) fun j _ => hk i j
  simp only [sum_neg_distrib,sum_add_distrib,←mul_sum] at e
  rw [sum_comm (f:=fun i j => |R j i| *U j^2)] at e
  simp only [←sum_mul,mul_comm (∑ j,|R _ j|) (_^2)] at e
  unfold debt form act
  linarith only [e]

lemma dominates_pos (h : Dominates M) (hs : Saddle.symm M) (U : Row N) (hU : U≠0) :
    0<form M U U := by
  have hh : Saddle.symm (M-seed N) := by
    intro i j
    simp only [Pi.sub_apply,hs i j,symmetric_seed N i j]
  have e : form (M-seed N) U U=form M U U-form (seed N) U U := by
    simp only [form,act,Pi.sub_apply,sub_mul,sum_sub_distrib,mul_sub]
  have d : form (seed N) U U=∑ i,U i^2*(share N i)⁻¹ := by
    simp only [form,seed,act_diag]
    exact sum_congr rfl fun i _ => by ring
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hU
  have hl : ∑ i,U i^2*debt (M-seed N) i < ∑ i,U i^2*(share N i)⁻¹ :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (sq_nonneg _))
      ⟨i,mem_univ i,mul_lt_mul_of_pos_left (h i) (sq_pos_of_ne_zero hi)⟩
  linarith only [e,d,hl,form_debt hh U]

lemma Dominates.positive (h : Dominates M) (hs : Saddle.symm M) : Positive M := by
  rw [Positive,Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp [Matrix.conjTranspose_apply,hs i j]
  intro v hv
  rw [star_trivial]
  exact dominates_pos h hs v hv

lemma Positive.formed (h : Positive M) : Formed M := by
  obtain ⟨U,he,_⟩ := Interp.FiniteGram.realize h.posSemidef
  exact ⟨U,fun i j => congrArg (fun P => P i j) he⟩

end PL01.Family.Coin.Fixed.Core.Star
