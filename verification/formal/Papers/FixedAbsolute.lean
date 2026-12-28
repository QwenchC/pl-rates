import Papers.FixedWeights
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

omit [CompleteSpace E]
def slope (n : ℕ) (α : ℝ) (j : ℕ) := if j=0 then factor n α else 2

def coeff (n : ℕ) (α : ℝ) (i j : ℕ) :=
  1+2*(tailSum n j-tailSum n i)-(if j=0 then shiftRate n α i else 0)

def offset (n : ℕ) (α : ℝ) (H : ℕ → E) (i : ℕ) :=
  ∑ j ∈ Finset.range i, coeff n α i j • H j

def drift (n : ℕ) (α : ℝ) (H : ℕ → E) (i : ℕ) :=
  ∑ j ∈ Finset.range i, slope n α j • H j

lemma first_drift (n : ℕ) (α : ℝ) (H : ℕ → E) :
    drift n α H 1=factor n α • H 0 := by simp [drift,slope]

lemma first_offset (hn : 0<n) (α : ℝ) (H : ℕ → E) :
    offset n α H 1=(α+factor n α*node n 1) • H 0 := by
  have hs := split_rate hn α
  rw [rate_zero hn] at hs
  rw [offset,Finset.range_one,Finset.sum_singleton,coeff,ite_eq_left rfl]
  congr 1
  linarith only [hs,split hn]

lemma drift_next (hi : 1 ≤ i) (n : ℕ) (α : ℝ) (H : ℕ → E) :
    drift n α H (i+1)=drift n α H i+(2:ℝ) • H i := by
  simp [drift,Finset.sum_range_succ,slope,show i≠0 by omega]

lemma offset_next (hi : 1 ≤ i) (ht : i<n) (α : ℝ) (H : ℕ → E) :
    offset n α H (i+1)=offset n α H i+H i+node n (i+1) • drift n α H (i+1) := by
  have hh (j : ℕ) : coeff n α (i+1) j=coeff n α i j+node n (i+1)*slope n α j := by
    rw [coeff,coeff,slope,split ht]
    split_ifs
    · linarith only [split_rate ht α]
    ring
  have he : coeff n α i i=1 := by simp [coeff,show i≠0 by omega]
  simp only [offset,drift,hh,add_smul,←smul_smul,Finset.sum_add_distrib,
    ←Finset.smul_sum,Finset.sum_range_succ,he,one_smul]

end Coin.Fixed
end PL01.Family
