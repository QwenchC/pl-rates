import Papers.KeelSchedule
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

def reserveCost (R : Schedule N) (n : ℕ) :=
  ∑ i : Ix N, if n< i.val then 1/R.step i else 0

lemma reserve_step (R : Schedule N) (hn : n<N) :
    reserveCost R n=1/R.step ⟨n+1,Nat.succ_lt_succ hn⟩+reserveCost R (n+1) := by
  let p : Ix N := ⟨n+1,Nat.succ_lt_succ hn⟩
  have he : (1:ℝ)/R.step p=∑ i : Ix N,if i=p then 1/R.step p else 0 := by simp
  rw [reserveCost,show (1:ℝ)/R.step ⟨n+1,Nat.succ_lt_succ hn⟩=1/R.step p from rfl,he,
    reserveCost,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i=p
  · subst i
    simp [p]
  have hv : i.val≠n+1 := fun e => h (Fin.ext e)
  rw [ite_eq_right h,zero_add]
  split_ifs <;> first | rfl | omega

lemma reserve_last (R : Schedule N) (hn : n+1=N) :
    reserveCost R n=1/R.step (Fin.last N) := by
  have e := reserve_step R (show n<N by omega)
  have he : reserveCost R N=0 := Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
  rwa [show (⟨n+1,by omega⟩ : Ix N)=Fin.last N from Fin.ext hn,hn,he,add_zero] at e

lemma regular_of_positive (h : Positive M) : Saddle.regular M Finset.univ := by
  have he : Saddle.part M Finset.univ=Matrix.of M := by
    ext i j
    simp [Saddle.part]
  rw [Saddle.regular,he]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit)

def SilentAfter (M : Mat N) (n : ℕ) := ∀ i j : Ix N, n< i.val → j< i → M i j=0

lemma SilentAfter.off (h : SilentAfter M n) (hs : symm M) (hi : n<p.val) (he : p≠q) :
    M p q=0 := by
  rcases lt_or_gt_of_ne he with e|e
  · rw [hs];exact h q p (hi.trans e) e
  exact h p q hi e

lemma SilentAfter.rate (h : SilentAfter (R.mat Z) n) (hi : n<p.val) :
    R.step p=R.mat Z p p := by
  rw [←R.amount Z,rowCost,dot_fin,firstSum,Finset.sum_eq_zero,add_zero]
  intro j _
  split
  next e => simp [h _ _ hi e]
  rfl

lemma SilentAfter.inverse (h : SilentAfter (R.mat Z) n) (hz : R.safe Z) (hi : n<p.val) :
    weightsAt (R.mat Z) p=1/R.step p := by
  have e := (regular_of_positive (R.pos hz)).active (Finset.mem_univ p)
  rw [act,Finset.sum_eq_single_of_mem p (Finset.mem_univ _)] at e
  · rw [←h.rate hi] at e
    exact (eq_div_iff (R.step_pos p).ne').mpr (by rw [mul_comm];exact e)
  exact fun j _ hj => by rw [h.off (R.sym _) hi (Ne.symm hj),zero_mul]

end PL01.Family.Coin.Fixed.Core.Star.Play
