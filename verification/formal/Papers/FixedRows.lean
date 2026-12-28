import Papers.FixedTable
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

def vary (N k l : ℕ) (t : ℝ) : Table :=
  fun i j => ideal N i j + if k ≤ i ∧ j=l then t else 0

def bump (k l : ℕ) (t : ℝ) (G : ℕ → E) (i : ℕ) :=
  if k ≤ i then t • G l else 0

omit [CompleteSpace E]
lemma front_step (N : ℕ) (G : ℕ → E) (i : ℕ) :
    front N G (i+1)=front N G i+wt N i • G i := Finset.sum_range_succ _ _

lemma ref_step (hi : i<N) (G : ℕ → E) :
    place (ideal N) G (i+1)=place (ideal N) G i+G i+
      (2*wt N (i+1)) • front N G (i+1) := by
  have he (j : ℕ) : ideal N (i+1) j=ideal N i j+2*wt N (i+1)*wt N j := by
    rw [ideal,ideal,wt_node,split hi]
    ring
  have hh : ideal N i i=1 := by simp [ideal]
  simp only [place,front,he,add_smul,←smul_smul,Finset.sum_add_distrib,
    ←Finset.smul_sum,Finset.sum_range_succ,hh,one_smul]

lemma variation (h : l<k) (G : ℕ → E) (N i : ℕ) (t : ℝ) :
    place (vary N k l t) G i=place (ideal N) G i+bump k l t G i := by
  simp only [place,vary,add_smul,Finset.sum_add_distrib]
  unfold bump
  by_cases hi : k ≤ i
  · have hv : l < i := by omega
    simp [hi,ite_smul,Finset.mem_range,hv]
  simp [hi]

lemma bump_step (k l : ℕ) (G : ℕ → E) (i : ℕ) (t : ℝ) :
    bump k l t G (i+1)=bump k l t G i+if k=i+1 then t • G l else 0 := by
  unfold bump
  split_ifs <;> first | omega | simp

lemma varied_step (h : l<k) (hi : i<N) (G : ℕ → E) (t : ℝ) :
    place (vary N k l t) G (i+1)=place (vary N k l t) G i+G i+
      (2*wt N (i+1)) • front N G (i+1)+(if k=i+1 then t • G l else 0) := by
  rw [variation h,variation h,ref_step hi,bump_step k l]
  abel

lemma neutral (N k l : ℕ) : vary N k l 0=ideal N := by
  ext i j
  simp [vary]

end Coin.Fixed
end PL01.Family
