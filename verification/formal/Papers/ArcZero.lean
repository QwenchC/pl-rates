import Papers.ArcCoordinates
/-! Degenerate duration. The clock interval may consist of a single point. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open Arcs (Chain)
variable {k m n : ℕ}
namespace Test
omit [Fintype ι]

theorem zero_time : Trip P 0 0 x y ↔ x=y ∧ ∀ i, P.slack i 0 x ≤ 0 := by
  constructor
  · rintro ⟨X,H⟩
    exact ⟨H.1.symm.trans H.2.1,fun i => by
      rw [← H.1];exact H.2.2.1 i 0 ⟨le_rfl,le_rfl⟩⟩
  rintro ⟨rfl,h⟩
  refine ⟨constant x,rfl,rfl,?_,?_⟩
  · intro i r hr
    rw [show r=0 by exact le_antisymm hr.2 hr.1]
    exact h i
  intro u v _ huv _
  simpa only [constant,sub_self,norm_zero] using sub_nonneg.mpr huv

end Test

end PL01.Family.Interp.Billiard
