import Papers.AsterStrict
import Papers.AsterBetaHeld
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}
namespace EastLaw
variable (N : EastLaw x y z k V b o w τ t l β r u γ e)
include N

lemma pos_start (i : Fin 3) : 0<chain (pairB x b z o w τ t u γ) (tailB x b z o t l β u γ) V i := by
  rw [N.at_left]
  exact N.start_pos i
lemma matrix_pos (ha : 0<a) (i j : Fin 3) :
    0<(N.law ha).L i j := by
  rw [law,N.roll.L_eq]
  exact div_pos (N.roll.product_pos N.pos_start N.open_time i j) (by positivity)
lemma movement (i : Fin 3) : area V r (step (chain (pairB x b z o w τ t u γ) (tailB x b z o t l β u γ)) (combined (pairB x b z o w τ t u γ) (tailB x b z o t l β u γ)) i)=
    (pairB x b z o w τ t u γ).displacement i+(tailB x b z o t l β u γ).displacement i := by
  have h := N.duo.steps i
  rwa [N.startA,N.finishB] at h
lemma displacement_pos (i : Fin 3) :
    0<(pairB x b z o w τ t u γ).displacement i+(tailB x b z o t l β u γ).displacement i := by
  rw [← N.movement]
  exact N.roll.step_pos N.pos_start N.open_time i
lemma psi (ha : 0<a) (i : Fin 3) : (N.law ha).ψ (V/r) i=
    ((pairB x b z o w τ t u γ).displacement i+(tailB x b z o t l β u γ).displacement i)/a := by
  rw [law,N.roll.psi_eq ha i ⟨le_rfl,N.roll.bounds.2⟩,
    mul_div_cancel₀ _ N.roll.pos.ne',N.movement]
lemma psi_pos (ha : 0<a) (i : Fin 3) : 0<(N.law ha).ψ (V/r) i := by
  rw [N.psi]
  exact div_pos (N.displacement_pos _) ha
lemma normalized : V/r∈Ico (0:ℝ) 1 :=
  ⟨N.roll.bounds.1,(div_lt_one N.roll.pos).mpr N.open_time⟩
end EastLaw

end PL01.Family.TwoQuery.Pattern
