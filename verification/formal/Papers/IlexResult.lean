import Papers.IlexHost
import Papers.IlexBounds
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped Classical RealInnerProductSpace
open Interp Module
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : Logic} {ι : Type} {l p u : ℝ} {f g : α → ℝ}

namespace Semidefinite

/-- Paper II §12. Even an unattained finite supremum or infimum of an
    algebraic SDP cannot equal one of these three transcendental values. -/
theorem obstruction {κ : Type} [Fintype ι] [Fintype κ]
    (P : Program ι κ) (H : Interior p l) (hp : IsAlgebraic ℚ p) (hl : IsAlgebraic ℚ l)
    (he : ¬Rates.Accept (√((p-l)/(p*(1-l))))) (t : ℝ) (ht : IsAlgebraic ℚ t)
    (ha : 1< t) (hb : t<1+boundary (param H)) :
    ∀ y∈({rate p l t,bestStep p l,rate p l (bestStep p l)}:Set ℝ),
      ¬IsLUB P.values y ∧ ¬IsGLB P.values y := by
  rw [← Rates.scale H] at he
  obtain ⟨hs,ho,hq⟩ := Rates.transcendental_rate H hp hl he
  intro y hy
  simp only [mem_insert_iff,mem_singleton_iff] at hy
  rcases hy with rfl|rfl|rfl
  · exact P.excluded (hs t ht ha hb)
  · exact P.excluded ho
  exact P.excluded hq

end Semidefinite

end PL01.Family.RealSigns
