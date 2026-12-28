import Papers.TrailPlate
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

variable {x y s c J : ℝ} {T : Set ℝ} {r₀ : ℝ → Bid} {Z : Set E} {L : Set (E × ℝ)}
variable {k : ℝ}

namespace Tilt
omit [CompleteSpace E]
lemma market (p : Tilt (δ^2) x y s c k J) (h : ∀ l ∈ T, l ≤ 1+k) :
    Market E δ x J T := by
  refine ⟨y,s,c,bid x y s,p.det,p.c₀,?_⟩
  intro Z A B C b
  refine ⟨walls A B C x y s k,?_,?_,?_,?_⟩
  · refine Or.inl ⟨0,left_mem_Icc.mpr zero_le_one,?_⟩
    rw [origin,b.ea,b.aa];simp
  · have h₀ := p.feasible b (l:=0) ⟨le_rfl,by linarith only [p.k₀]⟩
    simpa [bid,weight,Bid.lift,Bid.vec,b.ea] using h₀
  · refine ⟨x/2+y+k*s+c/2,p.loss,Or.inr ?_⟩
    rw [b.cc]
    congr 1
    ring
  · intro l hl hp
    exact ⟨p.feasible b ⟨hp,h _ hl⟩,p.active b hp⟩
end Tilt

end Coin.Trails
end PL01.Family
