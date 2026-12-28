import Papers.TrailArcSlack
import Papers.TrailArcTravel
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

omit [CompleteSpace E] in
lemma blend {P Q : E × ℝ} {Y v B : E} {e : ℝ} (hp : Pays Y v B e P)
    (hq : Pays Y v B e Q) (hi : i ∈ Icc (0:ℝ) 1) : Pays Y v B e (comb i P Q) := by
  have hh := sub_nonneg.mpr hi.2
  simp only [Pays,comb,inner_add_left,real_inner_smul_left]
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hp.1 hi.1,mul_le_mul_of_nonneg_left hq.1 hh]
  · linarith only [mul_le_mul_of_nonneg_left hp.2.1 hi.1,mul_le_mul_of_nonneg_left hq.2.1 hh]
  · linarith only [mul_le_mul_of_nonneg_left hp.2.2 hi.1,mul_le_mul_of_nonneg_left hq.2.2 hh]

namespace Frame
variable (f : Frame Z q)
def planes : Set (E × ℝ) := {p | p=origin f.A ∨
    (∃ i ∈ Icc (0:ℝ) 1, ∃ r ∈ Icc (0:ℝ) q.R, p=f.node i r) ∨
    ∃ s u y, q.Root s u y ∧ p=f.exit s u y}
def allow (l i r : ℝ) := min q.H (f.revenue l i r-aff (origin f.A) (f.atY l i r))
namespace Contact
variable {f : Frame Z q} (h : f.Contact l i r)
include h

lemma allow_mem : f.allow l i r ∈ Icc (0:ℝ) q.H :=
  ⟨le_min f.h.H.le (sub_nonneg.mpr h.left),min_le_left _ _⟩

lemma origin_pay :
    Pays (f.atY l i r) f.speed (f.move (f.allow l i r)) (f.revenue l i r) (origin f.A) := by
  refine ⟨(f.axes.first 1 1 1).ge,h.left,?_⟩
  change ⟪f.A,f.move (f.allow l i r)⟫ ≤ f.revenue l i r-aff (origin f.A) (f.atY l i r)
  rw [move,bend,f.axes.first]
  exact min_le_right _ _

lemma output_pay (z₀ : q.Root s u y) :
    Pays (f.atY l i r) f.speed (f.move (f.allow l i r)) (f.revenue l i r) (f.exit s u y) := by
  refine ⟨f.Gv z₀,h.free z₀,(f.Gmove h.allow_mem z₀).trans ?_⟩
  change q.H-f.allow l i r ≤ f.revenue l i r-aff (f.exit s u y) (f.atY l i r)
  rw [allow]
  rcases min_choice q.H (f.revenue l i r-aff (origin f.A) (f.atY l i r)) with he|he
  · rw [he,sub_self]
    exact sub_nonneg.mpr (h.free z₀)
  rw [he]
  linarith only [h.slack z₀]

lemma every (p : E × ℝ) (hp : p ∈ f.planes) :
    Pays (f.atY l i r) f.speed (f.move (f.allow l i r)) (f.revenue l i r) p := by
  rcases hp with rfl|⟨j,hj,s,hs,rfl⟩|⟨s,u,y,hs,rfl⟩
  · exact h.origin_pay
  · exact blend h.origin_pay ⟨(f.Tv s).ge,h.right s hs,
      (f.Tmove h.allow_mem hs).trans (sub_nonneg.mpr (h.right s hs))⟩ hj
  exact h.output_pay hs
end Contact
end Frame

end Arc

end Coin.Trails
end PL01.Family
