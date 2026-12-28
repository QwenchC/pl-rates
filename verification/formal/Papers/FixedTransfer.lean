import Papers.FixedSuffix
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

variable {G M T S H J : ℕ → E}
namespace Suffix
variable (m : Suffix F n e α G M T S H V Z)
include m

lemma process : Pass n e α (factor n α) (node n) G M (offset n α H) (drift n α H) H := by
  have hb := factor_bounds m.mode m.len
  refine ⟨m.len,m.err,⟨by linarith only [hb.1],hb.2⟩,initial m.mode m.len,first_offset m.len α H,
    first_drift n α H,m.tail,m.stop,fun _ _ => node_bounds _ _,
    fun _ hi ht => offset_next hi ht α H,fun _ hi _ => drift_next hi n α H,
    fun _ hi ht => (m.middle hi ht).short,?_,m.final⟩
  intro i hi ht
  have he := m.err
  have hu := (mult_rule m.mode hi ht).2.2
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hu (by positivity)) _)
    (m.middle hi ht).bound

theorem transfer : ⟪α • G 1+factor n α • M 0,H 0⟫ ≤ 25^n*(‖H 0‖^2+9*e) :=
  m.process.transfer

end Suffix

end Coin.Fixed
end PL01.Family
