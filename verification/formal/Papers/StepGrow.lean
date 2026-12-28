import Papers.StepColumn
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
lemma positive_gap (d : Scale R δ A) (hn : n<N)
    (ht : 0≤τ) (hr : τ≤R.η) (hi : 0< i) (h : A*(i:ℝ)-toll R.L n*τ ≤ r) : 0≤r := by
  have h1 : 1≤(i:ℝ) := by exact_mod_cast hi
  linarith only [le_mul_of_one_le_right d.Ap.le h1,d.unit,h,R.taxes hn.le ht hr]


namespace Data
variable (H₀ : Data R P G T Z A τ n) (I : Input R P Z q e) (d : Scale R δ A)
include H₀ I

include d
lemma grow (hn : n+1<N) :
    Data R (extended P e) (push n G (answer R A Z q e))
      (push n T (nextY R A Z q e (T n))) (moveZ R A Z q e) A (raised τ q) (n+1) := by
  have hp : 0 ≤ raised τ q := H₀.nn.trans (le_max_left _ _)
  have hr : raised τ q ≤ R.η := max_le H₀.radius I.near
  have hh := H₀.place I d
  have hb : toll R.L n*τ ≤ toll R.L (n+1)*raised τ q :=
    (le_add_of_nonneg_right (show 0 ≤ 2*R.L*‖q‖ by have := R.Lp;positivity)).trans
      (raise_size H₀.nn _ R.Lp _ _)
  refine ⟨H₀.gram_push I d hn,hn,hp,hr,H₀.mass_push I d,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · rw [push_new];exact hh.1
    rw [push_old _ _ (Nat.le_of_lt_succ hi)]
    exact mem_sup_left (H₀.tip i (by omega))
  · intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · rw [push_new];exact hh.2
    rw [push_old _ _ (Nat.le_of_lt_succ hi)]
    exact H₀.size i (by omega)
  · rw [push_old _ _ (Nat.zero_le n),push_old _ _ (Nat.zero_le n),H₀.head]
  · rw [push_old _ _ (Nat.zero_le n),H₀.first]
  · intro i hi j hj
    rcases hi.eq_or_lt with rfl|hi <;> rcases hj.eq_or_lt with rfl|hj
    · exact (gap_same _ _ _ _).ge
    · exact positive_gap d hn hp hr (by unfold off;omega) (H₀.new_row I (Nat.le_of_lt_succ hj))
    · rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|h
      · rw [adjacent I d]
      exact positive_gap d hn hp hr (by unfold off;omega) (H₀.new_column I d h.le)
    rw [gap_old (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj)]
    exact H₀.signs _ (by omega) _ (by omega)
  intro i hi j hj
  rcases hi.eq_or_lt with rfl|hi <;> rcases hj.eq_or_lt with rfl|hj
  · rw [gap_same,off_zero,Nat.cast_zero,mul_zero]
    exact sub_le_self _ (mul_nonneg (R.toll_pos _).le hp)
  · exact H₀.new_row I (by omega)
  · exact H₀.new_column I d (by omega)
  rw [gap_old (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj)]
  exact (sub_le_sub_left hb _).trans (H₀.lower _ (by omega) _ (by omega))

end Data

end PL01.Family.Coin.Fixed.Core.Steps
