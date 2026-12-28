import Papers.EqualChart
import Papers.PiecewiseTest
/-! The uniform formula for all curvatures including the strongly convex endpoint. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {Q : α → Prop} {x y : ℝ}
open scoped RealInnerProductSpace
open Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {X Y W : α → E}
open Interp Interp.Billiard
namespace Charts
variable {a l d s t w r : α → ℝ}
variable {P : α → Arena E ι}

variable {D : α → ι → Site E}
variable {p b : ℝ} [FiniteDimensional ℝ E] [Fintype ι] [Nonempty ι]

def proper (p l : ℝ) := 0<p ∧ p<1 ∧ 0≤l ∧ l≤p

lemma levels (h : Scalar L R f) : Scalar L R (fun z => level (f z)) :=
  h.div (Scalar.one.sub h)

lemma domain (h : Scalar L R f) (k : Scalar L R g) : Good L R (fun z => proper (f z) (g z)) :=
  (Scalar.zero.lt h).both ((h.lt .one).both ((Scalar.zero.le k).both (k.le h)))

theorem subanalytic [Full R] (hp : Scalar trig R f) (hl : Scalar trig R g)
    (hd : Samples trig R D) :
    Good trig R (fun z => proper (f z) (g z) ∧ Fits (f z) (g z) (D z)) := by
  let U (z : α) := proper (f z) (g z) ∧ g z < f z
  let A (z : α) := if U z then level (f z) else 1
  let B (z : α) := if U z then level (g z) else 0
  have hu : Good trig R U := (domain hp hl).both (hl.lt hp)
  have h : Dial trig R A B := by
    refine ⟨?_,?_,?_,?_,.inl rfl⟩
    · exact (Scalar.branch hu (levels hp) .one).congr fun z => by by_cases e : U z <;> simp [A,e]
    · exact (Scalar.branch hu (levels hl) .zero).congr fun z => by by_cases e : U z <;> simp [B,e]
    · intro z
      unfold B;split
      · next h0 => exact level_nn h0.1.2.2.1 (h0.2.trans h0.1.2.1)
      exact le_rfl
    intro z
    unfold A B;split
    · next h0 => exact level_lt h0.2 h0.1.2.1
    exact zero_lt_one
  have he := hd.ends (levels hp)
  refine ((domain hp hl).both (((hl.eq hp).both he).either
    ((hl.lt hp).both (hd.strict h)))).iff fun z => ?_
  apply and_congr_right
  rintro ⟨h1,h2,h3,h4⟩
  rw [representation h1 h2 h3 h4]
  rcases h4.eq_or_lt with e|e
  · simp only [e,lt_self_iff_false,true_and,false_and,or_false]
    exact (equality (level_pos h1 h2)).symm
  have h₀ : U z := ⟨⟨h1,h2,h3,h4⟩,e⟩
  simp [e.ne,e,A,B,h₀]

end Charts

end PL01.Family.RealSigns
