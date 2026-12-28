import Papers.FixedCommon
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
variable {d : ℝ}

def duo (N k : ℕ) (δ : ℝ) := (List.range k).flatMap
  (fun l => [vary N k l (√δ), vary N k l (-√δ)])
def pairs (N : ℕ) (δ : ℝ) := (List.range (N+1)).flatMap (fun k => duo N k δ)
def bundleTests (N k : ℕ) (oi : ℕ × ℕ) := (List.range k).map
  (fun j => table N oi.1 oi.2 (mark (N-oi.2) (j+1)))
def pile (N k : ℕ) (δ : ℝ) :=
  unitRow::ideal N::(pairs N δ ++ (schedule N).flatMap (bundleTests N k))
def budget (N k : ℕ) := 2+N*(N+1)+k*copies N

lemma duo_length (N k : ℕ) (δ : ℝ) : (duo N k δ).length=2*k := by
  unfold duo
  have hs : ∀ l : List ℕ, (l.flatMap (fun j => [vary N k j (√δ),vary N k j (-√δ)])).length=2*l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => rw [List.flatMap_cons,List.length_append,ih];simp;omega
  rw [hs]
  simp

lemma pairs_length (N : ℕ) (δ : ℝ) (m : ℕ) :
    ((List.range (m+1)).flatMap (fun k => duo N k δ)).length=m*(m+1) := by
  induction m with
  | zero => simp [List.range_succ,duo]
  | succ m ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp only [List.flatMap_singleton,duo_length]
    ring

lemma tests_length (N k : ℕ) (J : Jobs) :
    (J.flatMap (bundleTests N k)).length=k*J.length := by
  induction J with
  | nil => simp
  | cons a J ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    simp [bundleTests,Nat.mul_add,add_comm]

lemma size_pile (hn : 2 ≤ N) (k : ℕ) (δ : ℝ) : (pile N k δ).length=budget N k := by
  simp only [pile,List.length_cons,List.length_append,pairs,pairs_length,tests_length,
    number hn,budget]
  omega

lemma pokes (hk : k ≤ N) (hl : l<k) (ht : |t|=√δ) :
    vary N k l t ∈ pairs N δ := by
  refine List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨l,List.mem_range.mpr hl,?_⟩
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at ht
    simp [ht]
  rw [abs_of_nonpos h] at ht
  have hh : t= -√δ := by linarith
  simp [hh]

end Coin.Fixed
end PL01.Family
