import Papers.TrailArcBudget
import Papers.TrailArcScale
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc
open Seeds
variable {q : Data} {s u y i j b x k : ℝ}
variable {Z : Set E}

structure Fund (q : Data) (δ : ℝ) : Prop where
  h : q.Good
  hd : 0 < δ
  can : ∃ d τ, Wave (δ^2) d (level (δ^2) q.base) τ (q.H/q.x-q.b/q.m)
    (q.H^2/q.x+q.b^2/q.m) q.H ∧ 2/q.x+1/q.m ≤ 1/2+τ

theorem fund {w : Warp} (h : (setKit w).Safe) (u : (ref w).Bounds)
    (hd : 0<δ) (he : δ^2=w.η^3) : Fund (setup w) δ := by
  refine ⟨good h u,hd,(setKit w).dur,w.τ,?_,h.velocity.le⟩
  rw [he]
  exact h.wave

namespace Frame
variable {f : Frame Z q}
lemma Contact.feasible (h : f.Contact l i r) (s₀ : Fund q δ) (hl : 0 ≤ l) :
    fits (δ^2) f.A Z f.planes (f.atY l i r) (f.revenue l i r) := by
  obtain ⟨d,τ,hw,hv⟩ := s₀.can
  apply f.axes.valid hw hv _ h.allow_mem (h.side hl) (f.perp _ _ _) h.every
  exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left h.lower (sq_nonneg δ)) _,
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) (h.upper hl))⟩

theorem launch (f : Frame Z q) (s₀ : Fund q δ) :
    fits (δ^2) f.A Z f.planes f.A (EA f.A) := by
  have ht := f.initial.feasible s₀ le_rfl
  rwa [f.initial_value,show f.atY 0 1 0=f.A by simp [atY,mix]] at ht
end Frame

end Arc

end Coin.Trails
end PL01.Family
