import Papers.FixedReindex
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

variable {N : ℕ} {G H M T S : ℕ → E}

variable {o : ℕ}

variable {s : ℕ}

def sectionG (F : Smooth E) (N i l : ℕ) := gp F N (i+l)
def sectionT (F : Smooth E) (N i l : ℕ) := loc F N (i+l)
def rest (F : Smooth E) (N j : ℕ) := whole F N-partialSum F N (j+1)
def sectionR (F : Smooth E) (N i l : ℕ) := rest F N (i+l)

lemma split_rest (F : Smooth E) (hi : 1 ≤ j) (ht : j<N) :
    whole F N=gp F N j+partialSum F N j+rest F N j := by
  unfold rest partialSum
  rw [front_step,interior hi ht,one_smul]
  abel

lemma position (F : Smooth E) (hi : 1 ≤ i) (ht : i<N) :
    loc F N i=tip F (loc F N (i-1))+(2:ℝ) • partialSum F N i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  rw [Nat.succ_sub_one,tip,loc,played F _ (j+1),played F _ j,ref_step (by omega : j<N),
    interior hi ht,mul_one]
  rw [←played F _ j]
  rfl

lemma tail_cross (F : Smooth E) (hi : i ≤ N) (hl : l<N-i) :
    sectionR F N i l=node (N-i) (l+1) • sectionG F N i (l+1)+sectionR F N i (l+1) := by
  have he : wt N (i+l+1)=node (N-i) (l+1) := by
    rw [wt_node,node,node]
    split_ifs <;> first | rfl | omega
  rw [sectionR,sectionG,sectionR,rest,rest,partialSum,partialSum,←Nat.add_assoc,
    front_step N _ (i+l+1),he]
  abel

lemma tail_zero (F : Smooth E) (hi : i ≤ N) : sectionR F N i (N-i)=0 := by
  simp [sectionR,rest,Nat.add_sub_of_le hi,partialSum,whole,center]

lemma tip_cross (F : Smooth E) (hi : 1 ≤ i) (hl : 1 ≤ l) (ht : l<N-i) :
    tip F (sectionT F N i l)-tip F (sectionT F N i (l-1))=sectionG F N i l+
      (2:ℝ) • (whole F N-sectionG F N i l-sectionR F N i l) := by
  have he : whole F N-sectionG F N i l-sectionR F N i l=partialSum F N (i+l) := by
    rw [sectionG,sectionR,split_rest F (by omega : 1 ≤ i+l) (by omega : i+l<N)]
    abel
  rw [he,sectionT,sectionT,sectionG,show i+(l-1)=i+l-1 by omega]
  change loc F N (i+l)+gp F N (i+l)-_=_
  rw [position F (by omega : 1 ≤ i+l) (by omega : i+l<N)]
  abel

end Coin.Fixed
end PL01.Family
