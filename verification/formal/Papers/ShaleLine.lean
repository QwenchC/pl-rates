import Papers.DuneResult
import Papers.Lift
import Papers.AdaptiveLower
open Real Set Filter MeasureTheory Module Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Hidden
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many _root_.PL01.Family.Lift
variable {i j l n k d : ℕ} {p b c t r s h ε δ γ α τ ν : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K H L : Submodule ℝ E} {x y z w u v : E} {G : Smooth E}

abbrev Base := EuclideanSpace ℝ (Fin 4)
variable {F : Smooth Base} {A B : Base}

def protects (F : Smooth Base) (A B : Base) (r : ℝ) : Prop :=
  ∀ y∈Submodule.span ℝ ({A,B} : Set Base),r≤F.f y
def allowed (F : Smooth Base) (A : Base) (s : ℝ) (B : Base) (ε : ℝ) :=
  ‖B-(s • A-F.g (s • A))‖<ε*‖F.g (s • A)‖

structure Guard (F : Smooth Base) (A : Base) (p ε r : ℝ) : Prop where
  law : Admissible F p 0
  unit : F.f 0=1
  ne : A≠0
  first : ‖A+F.g 0‖≤ε*‖F.g 0‖
  next : ∀ s,∃ B,allowed F A s B ε ∧ protects F A B r

lemma selection (h : Guard F A p ε r) :
    ∃ U : ℝ → Base,Measurable U ∧ ∀ s,allowed F A s (U s) ε ∧ protects F A (U s) r := by
  classical
  let S : Set Base := {B | protects F A B r}
  obtain ⟨B,_,hb⟩ := h.next 0
  have : Nonempty S := ⟨⟨B,hb⟩⟩
  let u := TopologicalSpace.denseSeq S
  let P (s : ℝ) (n : ℕ) := allowed F A s (u n) ε
  have he (s : ℝ) : ∃ n,P s n := by
    obtain ⟨Y,h₁,h₂⟩ := h.next s
    have ho : IsOpen {B : S | allowed F A s B ε} :=
      isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
    exact (TopologicalSpace.denseRange_denseSeq S).exists_mem_open ho ⟨⟨Y,h₂⟩,h₁⟩
  have hm (n : ℕ) : MeasurableSet {s | P s n} := by
    have hc : Continuous (fun s : ℝ => s • A) := by fun_prop
    have ht := F.cont.comp hc
    exact (isOpen_lt (continuous_const.sub (hc.sub ht)).norm (continuous_const.mul ht.norm)).measurableSet
  have hu : Measurable (fun i => (u i).val) := measurable_of_countable _
  exact ⟨_,hu.comp (measurable_find he hm),fun s => ⟨Nat.find_spec (he s),(u _).property⟩⟩

end PL01.Family.Coin.Noise.OracleGame.Hidden
