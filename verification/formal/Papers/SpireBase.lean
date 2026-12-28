import Papers.WakeEvidence
import Papers.CoreRow
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}

abbrev Ix (N : ℕ) := Fin (N+1)
abbrev Row (N : ℕ) := Vec (Ix N)
abbrev Mat (N : ℕ) := Saddle.Grid (Ix N)
def coeff (N : ℕ) : Row N := fun i => wt N i.val
def share (N : ℕ) : Row N := fun i => coeff N i/(2*weight N)
def base (N : ℕ) : Mat N := fun i j => 2*coeff N i*coeff N j
def seed (N : ℕ) : Mat N := Saddle.diag (share N)
def free (N k : ℕ) : Finset (Ix N) :=
  Finset.univ.filter (fun i => i.val≠k ∧ i.val≠k+1)

def gap (k : ℕ) (D M : Mat N) : Row N :=
  fun j => residual (lift D) (lift M) k j.val
def meanLoss (D M : Mat N) := Core.score N (lift D) (lift M)
def origin (N k : ℕ) := gap k (base N) (seed N)

variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}

lemma wt_pos (hn : 0<N) : 0<weight N := lt_of_lt_of_le one_pos (weight_bound hn)
lemma coeff_pos (p : Ix N) : 0<coeff N p := Core.weight_pos _ _
lemma share_pos (hn : 0<N) (p : Ix N) : 0< share N p :=
  div_pos (coeff_pos p) (mul_pos (by norm_num) (wt_pos hn))

lemma total_coeff (hn : 0<N) : Saddle.total (coeff N)=weight N := by
  rw [←sum_weights hn,←Fin.sum_univ_eq_sum_range]
  rfl
lemma total_share (hn : 0<N) : Saddle.total (share N)=1/2 := by
  have hh := wt_pos hn
  simp only [share,Saddle.total,←sum_div]
  rw [show ∑ p,coeff N p=weight N from total_coeff hn]
  field_simp

lemma free_mem : p∈free N k ↔ p.val≠k ∧ p.val≠k+1 := by simp [free]

lemma subset (hk : k<N) : free N k≠Finset.univ := by
  intro e
  have h : (⟨k,by omega⟩ : Ix N)∈free N k := by rw [e];exact mem_univ _
  exact (free_mem.mp h).1 rfl

lemma exists_free (hn : 2≤N) (k : ℕ) : (free N k).Nonempty := by
  by_cases he : k=0
  · exact ⟨⟨2,by omega⟩,free_mem.mpr ⟨by simp [he],by simp [he]⟩⟩
  exact ⟨⟨0,by omega⟩,free_mem.mpr ⟨Ne.symm he,by simp⟩⟩

lemma lift_val (M : Mat N) (p q : Ix N) : lift M p.val q.val=M p q := by
  unfold lift
  rw [show Fin.ofNat (N+1) p.val=p by ext;simp [Fin.ofNat,Nat.mod_eq_of_lt p.isLt],
    show Fin.ofNat (N+1) q.val=q by ext;simp [Fin.ofNat,Nat.mod_eq_of_lt q.isLt]]

lemma gap_pin (k : ℕ) (D M : Mat N) : pin (free N k) (gap k D M)=gap k D M := by
  funext j
  rw [pin]
  split
  · rfl
  next h =>
    rw [free_mem] at h
    push Not at h
    rcases eq_or_ne j.val k with e|e
    · rw [gap,e,residual]
      ring
    rw [gap,h e,delta_same]

end PL01.Family.Coin.Fixed.Core.Star
