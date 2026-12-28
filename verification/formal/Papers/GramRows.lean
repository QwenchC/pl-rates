import Papers.GramBlock
/-! All height and inner-product constraints on the finite list at depth n. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.FiniteGram
open Submodule Module Matrix
open scoped MatrixOrder
variable {ι J : Type*}

open Req
variable {n : ℕ} {a m : ℝ} {d : ι → Site E}

abbrev Nodes (ι : Type*) (n : ℕ) := {u : Req ι // level u ≤ n}
noncomputable instance [Finite ι] : Fintype (Nodes ι n) := (level_finite ι n).fintype
abbrev Key (ι : Type*) (n : ℕ) := ι ⊕ Nodes ι n
abbrev Mat (ι : Type*) (n : ℕ) := Matrix (Key ι n) (Key ι n) ℝ

def rt (n : ℕ) (i : ι) : Nodes ι n := ⟨start i, Nat.zero_le _⟩
def key (n : ℕ) : ι ⊕ ι → Key ι n := Sum.elim Sum.inl (Sum.inr ∘ rt n)
def old (d : ι → Site E) : ι ⊕ ι → E := Sum.elim (fun i => (d i).g) (fun i => (d i).y)
abbrev G (i : ι) : Key ι n := Sum.inl i
abbrev V (u : Nodes ι n) : Key ι n := Sum.inr u

def gap (A : Mat ι n) (u v : Nodes ι n) :=
  A (V v) (V v)-2*A (V v) (V u)+A (V u) (V u)
def val (m : ℝ) (A : Mat ι n) (b : Nodes ι n → ℝ) (u : Nodes ι n) :=
  b u-m/2*A (V u) (V u)

structure Rows (a m : ℝ) (d : ι → Site E) (A : Mat ι n) (b : Nodes ι n → ℝ) : Prop where
  block : ∀ i j, A (key n i) (key n j)=⟪old d i,old d j⟫
  root : ∀ i, b (rt n i)=((d i).lift m).2
  nn : ∀ u, 0 ≤ val m A b u
  obs : ∀ i u, b (rt n i)+
    (A (G i) (V u)-A (G i) (V (rt n i))+
      m*(A (V (rt n i)) (V u)-A (V (rt n i)) (V (rt n i)))) ≤ b u
  mid : ∀ (u v w : Nodes ι n), w.val=combine u.val v.val →
    b w=(1/2:ℝ)*b u+(1/2:ℝ)*b v ∧
    ∀ j, A j (V w)=(1/2:ℝ)*A j (V u)+(1/2:ℝ)*A j (V v)
  down : ∀ (u v : Nodes ι n) (k : Fin n), v.val=refine u.val k →
    val m A b v + gap A u v/(2*time k) ≤ factor a m (time k)*val m A b u

lemma specialize (H : Host E) (d : ι → Site E) (i : ι ⊕ ι) :
    old (H.post ∘ d) i=H.send (old d i) := by
  cases i
  · rfl
  exact H.base _

lemma Rows.embedded (H : Host E) {A : Mat ι n} {b : Nodes ι n → ℝ} :
    Rows a m (H.post ∘ d) A b ↔ Rows a m d A b := by
  have hi (i j) :
      ⟪old (H.post ∘ d) i,old (H.post ∘ d) j⟫=⟪old d i,old d j⟫ := by
    rw [specialize,specialize,H.send.inner_map_map]
  have hr (i) : (((H.post ∘ d) i).lift m).2=((d i).lift m).2 := H.shift _ _
  constructor <;> intro h
  · exact ⟨by simp only [← hi];exact h.block,fun i => (h.root i).trans (hr i),h.nn,h.obs,h.mid,h.down⟩
  exact ⟨by simp only [hi];exact h.block,fun i => (h.root i).trans (hr i).symm,h.nn,h.obs,h.mid,h.down⟩
end Interp.FiniteGram
end PL01.Family
