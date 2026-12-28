import Papers.FixedAbsolute
import Papers.FixedFactors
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

/-- Reindex the changed query as 0, so the output is at index n. -/
structure Suffix (F : Smooth E) (n : ℕ) (e α : ℝ)
    (G M T S H : ℕ → E) (V Z : E) : Prop where
  ok : Supports F
  err : 0 ≤ e
  len : 0<n
  mode : Mode α
  orig : ∀ i ≤ n, negGrad F (T i)=G i
  diff : ∀ i<n, negGrad F (S i)-G i=H i
  tail : ∀ i<n, M i=node n (i+1) • G (i+1)+M (i+1)
  stop : M n=0
  prev : ∀ i, 1 ≤ i → i<n →
    tip F (T i)-tip F (T (i-1))=G i+(2:ℝ) • (Z-G i-M i)
  pos : ∀ i, 1 ≤ i → i ≤ n →
    S i=T i-shiftRate n α i • V+offset n α H i
  tight : ∀ i<n, fee F (T i) (T (i+1)) ≤ e
  shift : ∀ i, 1 ≤ i → i<n →
    shiftRate n α i*rem F (T i) (T i-V) ≤ e
  small : ∀ i, 1 ≤ i → i<n → shiftRate n α i*⟪G i-G (i+1),V⟫ ≤ e
  mass : ∀ i, 1 ≤ i → i<n → -‖H i‖^2/4-e ≤ ⟪Z,H i⟫
  common : F.f (T n) ≤ F.f (S n)+e

variable {G M T S H J : ℕ → E}
namespace Suffix
variable (m : Suffix F n e α G M T S H V Z)
include m

lemma middle (hi : 1 ≤ i) (ht : i<n) :
    Stage F e (shiftRate n α i) (mult n α i) (T i) (S i) (T (i-1)) (T (i+1))
      (G i) (G (i+1)) (Z-G i-M i) V (offset n α H i) (H i) (M i) Z := by
  have hr := less m.mode hi ht
  have hu := mult_rule m.mode hi ht
  refine ⟨m.ok,m.err,⟨hr.1,hr.2.le⟩,hu.1,hu.2.1,m.orig i ht.le,m.orig (i+1) ht,?_,
    m.pos i hi ht.le,m.prev i hi ht,?_,m.tight i ht,m.shift i hi ht,m.small i hi ht,
    by abel,m.mass i hi ht⟩
  · rw [m.orig i ht.le,m.diff i ht]
  have hh := m.tight (i-1) (by omega)
  rw [Nat.sub_add_cancel hi] at hh
  exact hh

lemma final :
    ⟪G n,offset n α H n⟫ ≤ ‖offset n α H n‖^2/2+e := by
  have hh : S n-T n=offset n α H n := by
    rw [m.pos n m.len le_rfl]
    simp [shiftRate,tailSum]
  have hu := rem_upper F (T n) (S n)
  rw [rem,m.orig n le_rfl,hh] at hu
  linarith only [hu,m.common]

end Suffix

end Coin.Fixed
end PL01.Family
