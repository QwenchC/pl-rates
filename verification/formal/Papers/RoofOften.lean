import Papers.RoofOrbit
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Trails.Arc.Shield Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
open MeasureTheory
open scoped ENNReal
variable {T : Rot E} {G F : Smooth E} {A₀ : Alg E} {N : ℕ}

def Often (ν : ℝ) (d n : ℕ) (good : Rot E → Prop) : Prop :=
  ∃ g : Rot E → ℝ≥0∞, Measurable g ∧
    (∫⁻ T, g T ∂(Relative.OneQuery.Haar.avg E)) ≤ n * allowance ν d ∧
    ∀ T, g T < 1 → good T

namespace Often
variable {f g : Rot E → Prop}

lemma trivial (h : ∀ T, f T) : Often ν d 0 f :=
  ⟨fun _ => 0,measurable_const,by simp,fun T _ => h T⟩

lemma imp (hf : Often ν d n f) (h : ∀ T, f T → g T) : Often ν d n g := by
  obtain ⟨u,hu,hb,hv⟩ := hf
  exact ⟨u,hu,hb,fun T ht => h T (hv T ht)⟩

lemma both (hf : Often ν d n f) (hg : Often ν d k g) :
    Often ν d (n+k) (fun T => f T ∧ g T) := by
  obtain ⟨u,hu,hb,hv⟩ := hf
  obtain ⟨v,hv',hb',hw⟩ := hg
  refine ⟨fun T => u T+v T,hu.add hv',?_,fun T h =>
    ⟨hv T (lt_of_le_of_lt le_self_add h),hw T (lt_of_le_of_lt le_add_self h)⟩⟩
  rw [lintegral_add_left hu,Nat.cast_add,add_mul]
  exact add_le_add hb hb'

lemma many {h : ℕ → Rot E → Prop} (hf : ∀ i < k, Often ν d 1 (h i)) :
    Often ν d k (fun T => ∀ i < k, h i T) := by
  induction k with
  | zero => exact trivial (by simp)
  | succ k ih =>
    refine ((ih (fun i hi => hf i (by omega))).both (hf k (by omega))).imp ?_
    intro T hT i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h1|rfl
    · exact hT.1 i h1
    exact hT.2
end Often

end PL01.Family.Oracle.Ill.Roof
