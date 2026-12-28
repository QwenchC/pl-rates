import Papers.ShieldMotion
import Papers.ShieldSizes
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

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}
namespace Arena.Site
variable {f : Arena E q ε ω R} (h : f.Site Y i r)
include h

lemma tax_mem : f.tax Y i r ∈ Icc (0:ℝ) (Hmin q ε) :=
  ⟨le_min f.law.hp.le (sub_nonneg.mpr h.left),min_le_left _ _⟩

lemma first :
    Pays Y (f.push Y) (f.stepVec (f.tax Y i r)) (f.pay Y i r) (origin f.A) := by
  refine ⟨(f.pushA Y).ge,h.left,?_⟩
  change ⟪f.A,f.stepVec (f.tax Y i r)⟫ ≤ f.pay Y i r-aff (origin f.A) Y
  rw [stepVec,bend,f.axes.first]
  exact min_le_right _ _

lemma output (z₀ : q.Root s u y) :
    Pays Y (f.push Y) (f.stepVec (f.tax Y i r)) (f.pay Y i r) (f.bill s u y) := by
  refine ⟨f.pushG _ z₀,h.free z₀,(f.stepG h.tax_mem z₀).trans ?_⟩
  change Hmin q ε-f.tax Y i r ≤ f.pay Y i r-aff (f.bill s u y) Y
  rw [tax]
  rcases min_choice (Hmin q ε) (f.pay Y i r-aff (origin f.A) Y) with he|he
  · rw [he,sub_self]
    exact sub_nonneg.mpr (h.free z₀)
  rw [he]
  linarith only [h.slack z₀]

lemma pays (p : E × ℝ) (hp : p ∈ f.menu) :
    Pays Y (f.push Y) (f.stepVec (f.tax Y i r)) (f.pay Y i r) p := by
  rcases hp with rfl|⟨j,hj,s,hs,rfl⟩|⟨s,u,y,hs,rfl⟩
  · exact h.first
  · exact blend h.first ⟨(f.pushT _ s).ge,h.right s hs,
      (f.stepT h.tax_mem hs).trans (sub_nonneg.mpr (h.right s hs))⟩ hj
  exact h.output hs

lemma go : ∃ d, Motion ε d (level ε (f.pay Y i r)) f.A (f.push Y) (f.stepVec (f.tax Y i r)) := by
  obtain ⟨d,τ,hw,hv⟩ := f.law.wave
  refine ⟨d,hw.motion h.heights ((f.push_len h.ball).trans hv) (f.axes.size h.tax_mem _)
    (f.push_dot _ _) (f.pushA Y).ge ?_⟩
  rw [stepVec,bend,f.axes.first]
  exact h.tax_mem.2

end Arena.Site

end Arc.Shield

end Coin.Trails
end PL01.Family
