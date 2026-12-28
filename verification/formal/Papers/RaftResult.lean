import Papers.RaftRank
open Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.TwoQuery
open Oracle Interp
set_option maxHeartbeats 1800000
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {p H k Q : ℝ}

namespace Slate

def objective (p : ℝ) := (chosen p).Q
def firstStep (p : ℝ) := 1+(chosen p).d
def nextStep (p : ℝ) :=
  if h : p∈Ioo (0:ℝ) 1 then (solution_all h.1 h.2).1.1.fit.out else 0
def retained (p : ℝ) :=
  if h : p∈Ioo (0:ℝ) 1 then (solution_all h.1 h.2).1.1.fit.adj else 0

lemma parameters (hp : 0<p) (hu : p<1) :
    nextStep p=(solution_all hp hu).1.1.fit.out ∧
    retained p=(solution_all hp hu).1.1.fit.adj := by
  have h : p∈Ioo (0:ℝ) 1 := ⟨hp,hu⟩
  rw [nextStep,retained,dite_eq_left h,dite_eq_left h]
  exact ⟨rfl,rfl⟩

theorem prescribed (hp : 0<p) (hu : p<1) :
    PolicyBound.{u} p (objective p) (chosen p).d (nextStep p) (retained p) := by
  rw [(parameters hp hu).1,(parameters hp hu).2]
  exact (solution_all hp hu).1.bound hp hu (solution_all hp hu).2

/-- The deterministic statement of Paper III in normalized units.
The dimension tests apply to arbitrary real Hilbert spaces. -/
theorem deterministic (hp : 0<p) (hu : p<1) :
    1<firstStep p ∧ 1< nextStep p ∧ 0<retained p ∧
    (∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V],
       ∀ F : Smooth V,Lift.convexPL p F →
        F.f (query F (Dual.policy (firstStep p-1) (nextStep p) (retained p)) 2)≤objective p*F.f 0) ∧
    (∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V],
       ∀ H : ℝ,0<H → ExactRank V p H (objective p)) := by
  obtain ⟨hd,hb,hc,hf,_⟩ := prescribed.{u} hp hu
  rw [firstStep,add_sub_cancel_left]
  exact ⟨lt_add_of_pos_right _ hd,hb,hc,hf,fun V _ _ _ _ h => exact_all V hp hu h⟩
end Slate

end PL01.Family.TwoQuery
