import Papers.GramWindows
/-! Paper II, Corollary on levels, with an actual PSD matrix and rank bound. -/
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
variable {x : Key ι n → E} {z : Req ι → E × ℝ} {b : Nodes ι n → ℝ}

theorem to_matrix (h : Window a m d z n) :
    ∃ (x : Key ι n → E) (b : Nodes ι n → ℝ), Rows a m d (gram ℝ x) b := by
  let x : Key ι n → E := Sum.elim (fun i => (d i).g) (fun u => (z u.val).1)
  let b : Nodes ι n → ℝ := fun u => (z u.val).2
  have H : Rep d x z b := by
    refine ⟨?_,fun _ => rfl,fun _ => rfl⟩
    rintro (i|i)
    · rfl
    exact congrArg Prod.fst (h.root i)
  exact ⟨x,b,H.rows h⟩

theorem to_vectors {A : Mat ι n} (h : Rows a m d A b)
    (hx : A=gram ℝ x) (he : ∀ i, x (key n i)=old d i) :
    ∃ z, Window a m d z n := by
  subst A
  let Z : Req ι → E × ℝ := fun u => if h : level u ≤ n then
    (x (V ⟨u,h⟩),b ⟨u,h⟩) else 0
  have H : Rep d x Z b := ⟨he,fun u => by simp [Z,u.property],fun u => by simp [Z,u.property]⟩
  exact ⟨Z,H.window h⟩

theorem capped [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι] [Nonempty ι]
    (ha : 0<a) (hm : m≤1/2) (d : ι → Site E) :
    (∃ F : Smooth E, Realizes F (a/(1+a)) (-m/(1-m)) (range d)) ↔
      ∀ n : ℕ, ∃ (A : Mat ι n) (b : Nodes ι n → ℝ),
        A.PosSemidef ∧ A.rank ≤ finrank ℝ E ∧ Rows a m d A b := by
  rw [fixed_dimension ha hm]
  apply forall_congr'
  intro n
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨x,b,h⟩ := to_matrix hz
    exact ⟨_,b,posSemidef_gram ℝ x,small x,h⟩
  rintro ⟨A,b,hp,hr,h⟩
  obtain ⟨x,hx,he⟩ := aligned hp hr h.block
  exact to_vectors h hx he

theorem uncapped [CompleteSpace E] {ι : Type u} [Fintype ι] [Nonempty ι]
    (ha : 0<a) (hm : m≤1/2) (d : ι → Site E) :
    (∃ (H : Host E) (F : Smooth H.V),
      Realizes F (a/(1+a)) (-m/(1-m)) (range (H.post ∘ d))) ↔
      ∀ n : ℕ, ∃ (A : Mat ι n) (b : Nodes ι n → ℝ), A.PosSemidef ∧ Rows a m d A b := by
  rw [arbitrary_dimension ha hm]
  apply forall_congr'
  intro n
  constructor
  · rintro ⟨H,z,hz⟩
    obtain ⟨x,b,h⟩ := to_matrix hz
    exact ⟨_,b,posSemidef_gram ℝ x,(Rows.embedded H).mp h⟩
  rintro ⟨A,b,hp,h⟩
  obtain ⟨H,x,hx,he⟩ := extend_block hp h.block
  exact ⟨H,to_vectors ((Rows.embedded H).mpr h) hx (fun i => (he i).trans (specialize H d i).symm)⟩
end Interp.FiniteGram
end PL01.Family
