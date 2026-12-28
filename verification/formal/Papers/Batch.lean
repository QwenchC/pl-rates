import Family.IBalance
import Family.RStrict
/-! Paper VI. One common hard instance for a family of policies run in parallel.
The number of new directions needed is charged to a common linear space. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle.Ill.Batch
open Module Submodule
variable {ε κ H s t z : ℝ} {n k b : ℕ} {q r v w p : ℝ}
variable {ι : Type v} {M : ι → Alg E}


structure Budget (M : ι → Alg E) (k b : ℕ) : Prop where
  start : ∃ W : Submodule ℝ E, finrank ℝ W ≤ k ∧ ∀ i, M i [] ∈ W
  more : ∀ (F : Smooth E) (n : ℕ) (W : Submodule ℝ E),
    (∀ i j, j ≤ n → F.g (query F (M i) j) ∈ W) →
    ∃ V : Submodule ℝ E, W ≤ V ∧ (∀ i, query F (M i) (n+1) ∈ V) ∧
      finrank ℝ V ≤ finrank ℝ W + b

def Spans (M : Alg E) : Prop := M []=0 ∧
  ∀ (F : Smooth E) (n : ℕ) (W : Submodule ℝ E),
    (∀ j, j ≤ n → F.g (query F M j) ∈ W) → query F M (n+1) ∈ W

lemma span_budget (h : ∀ i, Spans (M i)) : Budget M 0 0 := by
  refine ⟨⟨⊥,by simp,fun i => by simp [(h i).1]⟩,?_⟩
  intro F n W hw
  exact ⟨W,le_rfl,fun i => (h i).2 F n W (hw i),by simp⟩

def cap (k b n : ℕ) := k+1+(b+1)*n

lemma cap_step (k b n : ℕ) : cap k b (n+1) = cap k b n + b + 1 := by
  simp only [cap,Nat.mul_succ]
  omega

def Game (M : ι → Alg E) (n k b : ℕ) (ε q r : ℝ) :=
  ∃ Y S, ∃ W : Submodule ℝ E, ∃ D : Stage ε 1 Y S,
    D.lifted.fn.f 0=1 ∧ q ≤ (D.lifted.model.pt 0).2 ∧
    (∀ u ∈ S, u.1 ∈ W) ∧ finrank ℝ W ≤ cap k b n ∧
    (∀ i j, j ≤ n → query D.lifted.fn (M i) j ∈ W ∧
      q ≤ (D.lifted.model.pt (query D.lifted.fn (M i) j)).2) ∧
    ∀ i, r ≤ D.lifted.fn.f (query D.lifted.fn (M i) n)

lemma Game.finish (T : Game M n k b ε q r) :
    ∃ F : Smooth E, Coin.ConvexPL (1/(1+ε)) F ∧ F.f 0=1 ∧ (∃! x,F.f x=0) ∧
      ∀ i, r ≤ F.f (query F (M i) n) := by
  obtain ⟨Y,S,W,D,h0,_,_,_,_,hl⟩ := T
  let B := D.lifted
  have hm : IsLeast (Set.range B.fn.f) 0 :=
    ⟨⟨Y,B.zero_at rfl⟩,by rintro _ ⟨x,rfl⟩;exact (B.min_is x).1⟩
  exact ⟨B.fn,⟨B.strong,B.global_pl rfl,hm.isGLB⟩,h0,⟨Y,B.zero_at rfl,fun x => (B.min_is x).2⟩,hl⟩

variable [FiniteDimensional ℝ E]

omit [CompleteSpace E] in
lemma add_many [Fintype ι] (W : Submodule ℝ E) (X : ι → E) :
    ∃ V : Submodule ℝ E, W ≤ V ∧ (∀ i, X i ∈ V) ∧
      finrank ℝ V ≤ finrank ℝ W + Fintype.card ι := by
  let K := Submodule.span ℝ (Set.range X)
  refine ⟨W ⊔ K,le_sup_left,fun i => mem_sup_right (Submodule.subset_span (Set.mem_range_self _)),?_⟩
  have hk : finrank ℝ K ≤ Fintype.card ι := finrank_range_le_card X
  have he := finrank_sup_add_finrank_inf_eq W K
  omega

theorem unrestricted [Fintype ι] (M : ι → Alg E) : Budget M (Fintype.card ι) (Fintype.card ι) := by
  refine ⟨?_,fun F n W _ => add_many W (fun i => query F (M i) (n+1))⟩
  obtain ⟨V,_,hv,h⟩ := add_many ⊥ (fun i => M i [])
  exact ⟨V,by simpa using h,hv⟩

theorem from_zero [Fintype ι] (h : ∀ i,M i []=0) : Budget M 0 (Fintype.card ι) :=
  ⟨⟨⊥,by simp,fun i => by simp [h]⟩,fun F n W _ => add_many W (fun i => query F (M i) (n+1))⟩

end Oracle.Ill.Batch
end PL01.Family
