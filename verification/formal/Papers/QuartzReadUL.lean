import Papers.QuartzPath
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion.High
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
variable {Y : Upper.Data} {r : Bool} {a b t u v : ℝ}

open Plane
set_option maxHeartbeats 14000000
set_option maxRecDepth 64000
lemma arcsUL (h : Arcs lawUL (args Y.e Y.v) a b t) :
    (fixed Y false a t).Series ∧ (fixed Y false a t).Small ∧ (start Y).Small := by
  obtain ⟨h1,h2⟩ := h
  refine ⟨⟨small_of_square (x:=(fixed Y false a t).A) (h1 [false,false,true,false,true,false,true]),
    small_of_square (x:=(fixed Y false a t).H) (h1 [false,true,true,false,true]),
    small_of_square (x:=(fixed Y false a t).G) (h1 [true,true,false,true,false,true]),
    small_of_square (x:=(fixed Y false a t).J) (h1 [true,true,true,true,false,true])⟩,?_⟩
  rcases h2 with h2|h2
  ·
    exact ⟨⟨small_of_square (x:=Y.e*Y.U) (h2 [false,true,false,false,false,false,true,false,true,true,false,true]),
      small_of_square (x:=(fixed Y false a t).stride) (h2 [false,true,false,false,false,true,false,true,true,true])⟩,
      ⟨small_of_square (x:=Y.e*Y.U) (h2 [false,true,false,false,false,false,true,false,true,true,false,true]),
      small_of_square (x:=(start Y).stride) (h2 [true,true,false,false,false,true,false,true,true,true])⟩⟩
  ·
    exact ⟨⟨small_of_square (x:=Y.e*Y.U) (h2 [false,true,false,false,false,false,true,false,true,true,false,true]),
      small_of_square (x:=(fixed Y false a t).stride) (h2 [false,true,false,false,false,true,false,true,true,true])⟩,
      ⟨small_of_square (x:=Y.e*Y.U) (h2 [false,true,false,false,false,false,true,false,true,true,false,true]),
      small_of_square (x:=(start Y).stride) (h2 [true,true,false,false,false,true,false,true,true,true])⟩⟩

lemma readUL (H : Y.Good) (h : Sound lawUL (args Y.e Y.v)) :
    ∃ a, Record Y false a := by
  obtain ⟨a,ha,hc⟩ := h
  have ht : (0:ℝ)∈Icc 0 (oldT Y) := left_mem_Icc.mpr ((oldT_eq Y).symm ▸ H.T.le)
  have hg (t : ℝ) (h₀ : t∈Icc (0:ℝ) 1) := arcsUL (Y:=Y) (hc 0 ht t h₀).2
  exact ⟨a,ha,fun b hb t ht' => (hc b hb t ht').1,fun t h' => (hg t h').1,
    fun t h' => (hg t h').2.1,(hg 0 (left_mem_Icc.mpr zero_le_one)).2.2⟩

end PL01.Family.TwoQuery.Slate.Motion.High
