import Papers.TrailCases
import Papers.TrailNear
import Papers.TrailDouble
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

variable {x b j h P Q R g k J τ p : ℝ} {T : Set ℝ} {Z : Set E} {L : Set (E × ℝ)}

namespace Bridge
def choose (x m g R j h u : ℝ) := if x+m+R ≤ u*x then endpoint x m g else proposal x m g j h

omit [CompleteSpace E]
variable (w : Bridge δ x m R g b d τ)
include w
lemma market (hu : 0 ≤ l) (hl : l*x ≤ x+m+R)
    (ht : ∀ u ∈ T, 0 ≤ u → x+m+R ≤ u*x ∨ u=l) :
    Market E δ x (x+m+g) T := by
  obtain ⟨j,h,root⟩ := Trails.root w.x₀ w.g₀.le w.H₀.le w.small.le hu hl
  refine ⟨m,0,x,choose x m g R j h,by simpa using mul_pos w.x₀ w.m₀,w.x₀,?_⟩
  intro Z A B C f
  let q : Axes Z A B C x m := ⟨f,w.x₀,w.m₀⟩
  refine ⟨walls A B C x m g l j h,by simp [walls],w.firstSite q root,?_,?_⟩
  · refine ⟨x+m+g,le_rfl,?_⟩
    rw [f.cc,show -(x+m+g)+x/2=star x m g by unfold star;ring]
    simp [walls]
  · intro u h' hh
    unfold choose
    split
    next he =>
      refine ⟨w.farSite q root he,?_⟩
      have hv : (endpoint x m g).vec A B=B := by simp [Bid.vec,endpoint]
      rw [hv,(axis_coordinates q g u).2.1]
      change (B,star x m g+m) ∈ _
      simp [walls]
    next he =>
      obtain h₁|h₁ := ht u h' hh
      · contradiction
      subst u
      exact ⟨w.middleSite q root,by simp [walls]⟩

lemma one_free (h : ∀ u ∈ T, 0 ≤ u → x+m+R ≤ u*x ∨ u=r) :
    Market E δ x (x+m+g) T := by
  by_cases hr : 0 ≤ r ∧ r*x ≤ x+m+R
  · exact w.market hr.1 hr.2 h
  apply w.market (l:=0) le_rfl (by linarith only [w.x₀,w.m₀,w.g₀,w.H₀])
  intro u hu hn
  rcases h u hu hn with hf|rfl
  · exact Or.inl hf
  exact Or.inl (le_of_not_ge (fun hv => hr ⟨hn,hv⟩))
end Bridge

omit [CompleteSpace E] in
lemma both {y s c : ℝ} (lo : Tilt (δ^2) x y s c k (x+m+g))
    (hi : Bridge δ x m R g b d τ) (hk : m+R ≤ k*x) (l r : ℝ) :
    Market E δ x (x+m+g) {l,r} := by
  by_cases hl : l ≤ 1+k
  · by_cases hr : r ≤ 1+k
    · apply lo.market
      simpa [Set.forall_mem_insert] using And.intro hl hr
    apply hi.one_free (r:=l)
    rintro u hu _
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl
    · exact Or.inr rfl
    exact Or.inl (by linarith only [hk,mul_le_mul_of_nonneg_right (le_of_not_ge hr) hi.x₀.le])
  apply hi.one_free (r:=r)
  rintro u hu _
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
  rcases hu with rfl|rfl
  · exact Or.inl (by linarith only [hk,mul_le_mul_of_nonneg_right (le_of_not_ge hl) hi.x₀.le])
  exact Or.inr rfl

end Coin.Trails
end PL01.Family
