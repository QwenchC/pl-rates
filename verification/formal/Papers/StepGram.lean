import Papers.StepPush
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

variable {R : Constants N}

omit [FiniteDimensional ℝ E]
lemma anchor_sym (A : ℝ) (N i j : ℕ) : anchor A N i j=anchor A N j i := by
  by_cases h : i=j
  · rw [h]
  simp [anchor,h,Ne.symm h]

lemma Approx.extend (a₀ : Approx R P G Z A τ n)
    (hp : P≤V) (hu : U∈V) (hb : ‖U‖≤R.L) (hz : v∈V) (hv : ⟪U,v⟫=1)
    (ho : ∀ i≤ n, ⟪G i,v⟫=1) (hs : τ≤ s)
    (hh : |‖U‖^2-A/wt N (n+1)|≤3*R.L*s)
    (hc : ∀ i≤ n, |⟪U,G i⟫|≤3*R.L*s) : Approx R V (push n G U) v A s (n+1) := by
  have h (i : ℕ) (hi : i≤ n+1) : push n G U i∈V ∧ ‖push n G U i‖≤R.L ∧ ⟪push n G U i,v⟫=1 := by
    rcases hi.eq_or_lt with rfl|hi
    · rw [push_new];exact ⟨hu,hb,hv⟩
    have ht := Nat.le_of_lt_succ hi
    rw [push_old _ _ ht]
    exact ⟨hp (a₀.mem i ht),a₀.norm i ht,ho _ ht⟩
  refine ⟨fun i h₁ => (h i h₁).1,fun i h₁ => (h i h₁).2.1,?_,hz,fun i h₁ => (h i h₁).2.2⟩
  intro i hi j hj
  rcases hi.eq_or_lt with rfl|hi <;> rcases hj.eq_or_lt with rfl|hj
  · rw [push_new,real_inner_self_eq_norm_sq,anchor,ite_eq_left rfl]
    exact hh
  · rw [push_new,push_old _ _ (Nat.le_of_lt_succ hj),anchor,ite_eq_right hj.ne,sub_zero]
    exact hc _ (by omega)
  · rw [push_new,push_old _ _ (Nat.le_of_lt_succ hi),anchor,ite_eq_right hi.ne',sub_zero,real_inner_comm]
    exact hc _ (by omega)
  rw [push_old _ _ (Nat.le_of_lt_succ hi),push_old _ _ (Nat.le_of_lt_succ hj)]
  exact (a₀.gram i (by omega) j (by omega)).trans
    (mul_le_mul_of_nonneg_left hs (by have := R.Lp;positivity))

end PL01.Family.Coin.Fixed.Core.Steps
