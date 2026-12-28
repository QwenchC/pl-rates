import Papers.SpireScale
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}

def bump (p q : Ix N) : Mat N := fun i j => if i=p then if j=q then 1 else 0 else 0
def atom (p q : Ix N) : Mat N := if p=q then bump p q else bump p q+bump q p

def offMat (O : Mat N) : Mat N := fun i j =>
  if j< i then O i j else if i<j then O j i else 0

def rebuild (U : Row N) (O : Mat N) : Mat N := fun i j =>
  if i=j then (1-act (offMat O) U i)/U i else offMat O i j

lemma off_mirror (O : Mat N) : symm (offMat O) := by
  intro i j
  unfold offMat
  rcases lt_trichotomy i j with h|h|h
  · rw [ite_eq_right (not_lt.mpr h.le),ite_eq_left h,ite_eq_left h]
  · rw [h]
  rw [ite_eq_left h,ite_eq_right (not_lt.mpr h.le),ite_eq_left h]

lemma matrix_symm (U : Row N) (O : Mat N) : symm (rebuild U O) := by
  intro i j
  by_cases h : i=j
  · rw [h]
  rw [rebuild,rebuild,ite_eq_right h,ite_eq_right (Ne.symm h)]
  exact off_mirror O i j

lemma element (h : q<p) : rebuild U O p q=O p q := by
  simp [rebuild,offMat,h,h.ne']

lemma rebuild_zero (U : Row N) : rebuild U 0=Saddle.diag U := by
  funext i j
  simp [rebuild,offMat,Saddle.diag,act]

lemma rebuild_act (hp : ∀ i,0<U i) (O : Mat N) (i : Ix N) :
    act (rebuild U O) U i=1 := by
  have h : act (offMat O) U i=∑ j∈Finset.univ.erase i, offMat O i j*U j := by
    rw [act,←add_sum_erase _ _ (mem_univ i)]
    simp [offMat]
  rw [act,←add_sum_erase _ _ (mem_univ i),rebuild,ite_eq_left rfl,div_mul_cancel₀ _ (hp i).ne']
  have he : ∑ j∈Finset.univ.erase i, rebuild U O i j*U j=act (offMat O) U i := by
    rw [h]
    exact sum_congr rfl fun j hj => by rw [rebuild,ite_eq_right (mem_erase.mp hj).1.symm]
  rw [he,sub_add_cancel]

lemma weights (hp : ∀ i,0<U i) (h : regular (rebuild U O) Finset.univ) :
    Saddle.coef (rebuild U O) Finset.univ=U :=
  h.unique U (fun i _ => rebuild_act hp O i) fun i hi => (hi (mem_univ i)).elim

lemma mass_eq (hp : ∀ i,0<U i) (h : regular (rebuild U O) Finset.univ) :
    Saddle.mass (rebuild U O)=Saddle.total U := by
  rw [Saddle.mass,weightI,weights hp h]

def debitAt (k : ℕ) (D M : Mat N) := debit (lift D) (lift M) k
def tariff (k : ℕ) (δ m : ℝ) (A : Jet (Ix N)) (D M : Mat N) :=
  2*m^2*(δ^2*debitAt k D M+Saddle.bound δ A M (gap k D M))
def taxD (k : ℕ) (δ m : ℝ) (A : Jet (Ix N)) (D M : Mat N) (p q : Ix N) :=
  tariff k δ m A (D+bump p q) M-tariff k δ m A D M

end PL01.Family.Coin.Fixed.Core.Star
