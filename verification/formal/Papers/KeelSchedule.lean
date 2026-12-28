import Papers.FleetParameters
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}

structure Schedule (N : ℕ) where
  B : Slot N
  δ : ℝ
  η : ℝ
  rad : ℝ
  good : Laws B δ η rad

namespace Schedule
variable (R : Schedule N)

def mat (Z : Mat N) := build R.B R.η Z
def plan (Z : Mat N) := trial R.B R.η Z
def cost (n : ℕ) := billAt R.B n
def ht (n : ℕ) := heightAt R.B R.δ n
def step (p : Ix N) := rateAt R.B p
def prize := 1-R.δ^2*earn R.B
def safe (Z : Mat N) := triangular Z ∧ ‖Z‖≤R.rad

include R
lemma hn : 2≤N := R.good.count
lemma hd : 0<R.δ := R.good.scale
lemma unit : 0<R.η := R.good.norm
lemma hp : 0<R.rad := R.good.radius
lemma step_pos (p : Ix N) : 0<R.step p := R.good.cost _
lemma charge (hi : i≤N) : 0≤R.cost i := bill_nn R.good.cost hi
lemma room (hi : i≤N) : R.ht i∈Icc (0:ℝ) 1 :=
  ⟨(R.good.ht i hi).le,sub_le_self _ (mul_nonneg (sq_nonneg _) (R.charge hi))⟩
lemma lower (hi : i≤j) (hj : j≤N) : R.ht j≤R.ht i := height_le R.good.cost hi hj _
lemma grow (hn : n<N) : R.cost (n+1)=R.cost n+R.step ⟨n+1,Nat.succ_lt_succ hn⟩ :=
  bill_step _ hn
lemma start : R.cost 0=matrix R.B 0 0/2 := bill_zero _
lemma law (h : R.safe Z) : Legal R.B R.δ R.η Z := R.good.rows Z h.1 h.2
lemma pos (h : R.safe Z) : Positive (R.mat Z) := (R.law h).defPos
lemma sym (Z : Mat N) : Saddle.symm (R.mat Z) := answer_symm _ _ _ _
lemma diagonal (h : R.safe Z) (i j : Ix N) : R.mat Z i j≤R.mat Z i i := (R.law h).diag _ _
lemma amount (Z : Mat N) (i : Ix N) :
    rowCost i (R.plan Z) (R.mat Z)=R.step i := diagonal_reply _ _ _ _ _
lemma debit (Z : Mat N) (hi : i≤N) :
    debitAt i (R.plan Z) (R.mat Z)=R.cost i := debit_reply _ _ _ _ hi
lemma start_entry (Z : Mat N) : R.mat Z 0 0=matrix R.B 0 0 := by
  have e := edge_zero R.B (adjust (mid N) R.η Z) (wind (mid N) R.η Z) 1
  exact (lift_val (R.mat Z) 0 0).symm.trans (e.trans (lift_val (matrix R.B) 0 0))

lemma blank : R.safe 0 := by
  exact ⟨fun i j h => (h rfl).elim,by rw [norm_zero];exact R.hp.le⟩
lemma last (h : R.safe Z) (q : Ix N) (hq : q<Fin.last N) : R.mat Z (Fin.last N) q=0 := by
  rw [mat,build_entry hq,R.good.last q hq,h.1.last]
  ring
lemma final_cost (h : R.safe Z) : R.step (Fin.last N)=R.mat Z (Fin.last N) (Fin.last N) := by
  rw [←R.amount Z,rowCost,dot_fin,firstSum,Finset.sum_eq_zero,add_zero]
  intro j _
  split
  next hj => simp [R.last h _ hj]
  rfl
lemma last_value (hn : n+1=N) : earn R.B=R.cost n+R.step (Fin.last N)/2 := by
  have he : lift (matrix R.B) N N=matrix R.B (Fin.last N) (Fin.last N) :=
    lift_val _ (Fin.last N) (Fin.last N)
  have hi : R.step (Fin.last N)=matrix R.B (Fin.last N) (Fin.last N) := by
    rw [step,rateAt,rowCost,dot_fin,firstSum,Finset.sum_eq_zero,add_zero]
    intro j _
    split
    next hj => simp [R.good.last _ hj]
    rfl
  rw [←R.good.goal,meanLoss,score_eq (by omega),he,←hi]
  have hc := R.grow (show n<N by omega)
  rw [show (⟨n+1,by omega⟩ : Ix N)=Fin.last N from Fin.ext hn,hn] at hc
  change R.cost N-_=_
  linarith only [hc]
end Schedule

end PL01.Family.Coin.Fixed.Core.Star.Play
