import Family.ABlock
/-! Replicating a Lipschitz tail at a finite list of times. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp
namespace Arcs
open Module Submodule
variable {ι : Type*} [Fintype ι] {g : ι → E} {I J : Finset ι}
variable {a b c d r s t z : ℝ} {x y q : E} {U : ℝ → E} {Z : ℝ → ℝ}

omit [CompleteSpace E]
open scoped Classical

def Traced (D : ℝ → E) (b : ℝ) : Prop :=
  D b = 0 ∧ ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b, s ≤ t → ‖D s-D t‖ ≤ t-s

def Possible (g : ι → E) (H : ι → ℝ) (b : ℝ) (D : ℝ → E) : Prop :=
  Traced D b ∧ ∀ t ∈ Icc 0 b, ∀ i, H i ≤ t^2/2+⟪g i,D t⟫



variable {S : Finset ℝ} {D : ℝ → E}

def tail {M : Type*} [AddCommMonoid M] (S : Finset ℝ) (f : ℝ → M) (s : ℝ) : M :=
  ∑ t ∈ S, if s ≤ t then f t else 0

structure Mesh (S : Finset ℝ) (b : ℝ) (d : ℝ → ℝ) : Prop where
  inside : ∀ s ∈ S, s ∈ Icc 0 b
  nn : ∀ s ∈ S, 0 ≤ d s
  width : ∀ s ∈ S, tail S d s = b-s

private lemma extension {M : Type*} [AddCommMonoid M] {f : ℝ → M}
    (hx : ∀ t ∈ S, a < t) (u : M) :
    let F := fun t => if t=a then u else f t
    tail (insert a S) F a = u + ∑ t ∈ S, f t ∧
      ∀ s ∈ S, tail (insert a S) F s = tail S f s ∧ F s=f s := by
  have ha : a ∉ S := fun hh => lt_irrefl a (hx a hh)
  dsimp only
  constructor
  · rw [tail,Finset.sum_insert ha,ite_eq_left (le_refl _),ite_eq_left rfl]
    congr 1
    exact Finset.sum_congr rfl fun t ht => by
      rw [ite_eq_left (hx t ht).le,ite_eq_right (hx t ht).ne']
  intro s hs
  refine ⟨?_,ite_eq_right (hx s hs).ne'⟩
  rw [tail,Finset.sum_insert ha,ite_eq_right (not_le.mpr (hx s hs)),zero_add,tail]
  exact Finset.sum_congr rfl fun t ht => by rw [ite_eq_right (hx t ht).ne']

omit [InnerProductSpace ℝ E] in
lemma Traced.grid (h : Traced D b) (hs : ∀ s ∈ S, s ∈ Icc 0 b) :
    ∃ (d : ℝ → ℝ) (V : ℝ → E), Mesh S b d ∧
      ∀ s ∈ S, ‖V s‖ ≤ d s ∧ tail S V s = D s := by
  induction S using Finset.induction_on_min with
  | empty => exact ⟨0,0,⟨hs,by simp,by simp⟩,by simp⟩
  | insert a S hx ih =>
    have ha := hs _ (Finset.mem_insert_self a S)
    have hs' (s : ℝ) (hm : s ∈ S) := hs _ (Finset.mem_insert_of_mem hm)
    obtain ⟨d,V,m,hV⟩ := ih hs'
    obtain ⟨r,hr,he,hc,hf⟩ : ∃ r ∈ Icc 0 b, a ≤ r ∧
        ∑ t ∈ S,d t = b-r ∧ ∑ t ∈ S,V t = D r := by
      rcases S.eq_empty_or_nonempty with rfl|hne
      · exact ⟨b,⟨ha.1.trans ha.2,le_rfl⟩,ha.2,by simp,by simp [h.1]⟩
      let r := S.min' hne
      have hmr : r ∈ S := S.min'_mem hne
      have eq : ∑ t ∈ S,d t = tail S d r := Finset.sum_congr rfl fun t ht =>
        (ite_eq_left (S.min'_le t ht)).symm
      have eq' : ∑ t ∈ S,V t = tail S V r := Finset.sum_congr rfl fun t ht =>
        (ite_eq_left (S.min'_le t ht)).symm
      exact ⟨r,hs' r hmr,(hx r hmr).le,eq.trans (m.width r hmr),
        eq'.trans (hV r hmr).2⟩
    have h1 := extension (f:=d) hx (r-a)
    have h2 := extension (f:=V) hx (D a-D r)
    dsimp only at h1 h2
    refine ⟨fun t => if t=a then r-a else d t,
      fun t => if t=a then D a-D r else V t,⟨hs,?_,?_⟩,?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · rw [ite_eq_left rfl];exact sub_nonneg.mpr he
      rw [(h1.2 _ ht).2]
      exact m.nn t ht
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · rw [h1.1,hc];ring
      exact (h1.2 _ ht).1.trans (m.width _ ht)
    · intro t ht
      dsimp only
      rcases Finset.mem_insert.mp ht with rfl | ht
      · rw [ite_eq_left rfl,ite_eq_left rfl,h2.1,hf,sub_add_cancel]
        exact ⟨h.2 _ ha _ hr he,rfl⟩
      rw [(h1.2 _ ht).2,(h2.2 _ ht).1,(h2.2 _ ht).2]
      exact hV t ht
