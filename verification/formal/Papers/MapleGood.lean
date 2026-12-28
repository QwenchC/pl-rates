import Papers.MapleNode
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart} {z : ℝ}
variable {P : Node} {F : ℝ → Node}
namespace Node.Good
variable (H : P.Good z)
include H

lemma y : 0<P.y := Real.sqrt_pos.mpr (sub_pos.mpr H.side)
lemma b : 0<P.b := Real.sqrt_pos.mpr H.pos
lemma k : 0<P.k := div_pos (sub_pos.mpr H.front) H.y
lemma o : 0<P.o := div_pos H.y H.b
lemma l : 0<P.l z := lengthT_pos H.zpos _
lemma w : 0<P.w z :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (add_pos (one_div_pos.mpr H.pos)
    (one_div_pos.mpr (sq_pos_of_pos H.zpos))))
lemma y2 : P.y^2=P.B-P.x^2 := sq_sqrt (sub_pos.mpr H.side).le
lemma b2 : P.b^2=P.B := sq_sqrt H.pos.le
lemma ellipse : P.x^2+P.y^2=P.B := by rw [H.y2];ring
lemma o2 : P.o^2=1-P.x^2*(1/P.B) := by
  have h := H.pos
  rw [Node.o,div_pow,H.y2,H.b2]
  field_simp
lemma τo : P.o*P.τ=1-P.x*(1/P.B) := by
  rw [Node.τ,mul_div_cancel₀ _ H.o.ne'];ring
lemma centre : P.x+P.y*P.k=1 := by rw [Node.k,mul_div_cancel₀ _ H.y.ne'];ring
lemma w2 : 1/(P.w z)^2=1/P.B+1/z^2 := by
  rw [Node.w,div_pow,one_pow,one_div_one_div,sq_sqrt (Real.sqrt_pos.mp (one_div_pos.mp H.w)).le]
lemma r2 : P.r^2=P.r2 := by rw [Node.r,reach_sq H.b,H.b2];rfl
lemma r : 0<P.r := reach_pos H.b _
lemma free : Free P.x P.y z P.k (Pattern.depth P.k z) (Pattern.width P.k) :=
  free_of H.y H.zpos H.k H.centre
lemma side_of (he : P.x≤P.B) : Side P.x P.y z P.k (Pattern.depth P.k z) P.b P.o (P.w z) P.τ := by
  refine ⟨H.free.toHub,H.b,H.b2.trans H.ellipse.symm,rfl,?_,H.w,?_,?_⟩
  · rw [H.b2,Node.τ,div_mul_cancel₀ _ H.o.ne'];ring
  · rw [H.b2,H.w2]
  exact div_nonneg (sub_nonneg.mpr ((div_le_one H.pos).mpr he)) H.o.le
end Node.Good

end PL01.Family.TwoQuery.Slate.Motion
