import Papers.AsterBetaLaw
import Papers.AsterTouch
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

lemma at_left : chain (pairB x b z o w τ t u γ) (tailB x b z o t l β u γ) V=(pairB x b z o w τ t u γ).along τ := by
  rw [← N.startA];exact N.duo.start
lemma at_mid : chain (pairB x b z o w τ t u γ) (tailB x b z o t l β u γ) (reach w t)=(pairB x b z o w τ t u γ).along t := by
  change chain (pairB x b z o w τ t u γ) (tailB x b z o t l β u γ) (pairB x b z o w τ t u γ).hi=(pairB x b z o w τ t u γ).along (pairB x b z o w τ t u γ).k
  rw [chain,glue_l _ _ le_rfl,N.pair_ready.endval]
lemma held₀ (ha : 0<a) : held (N.law ha) r 0 V V := by
  apply N.roll.stop ha 0 ⟨le_rfl,N.open_time.le⟩
  rw [N.at_left]
  have ho := N.front
  change u*γ*t*(0/τ+1/o)=u*x
  rw [zero_div,zero_add,mul_assoc u γ t,N.mass]
  field_simp
lemma held₁ (ha : 0<a) : held (N.law ha) r 1 V r := N.roll.all_held ha 1
lemma held₂ (ha : 0<a) : held (N.law ha) r 2 V (reach w t) := by
  rcases N.face with h|h
  · apply N.roll.stop ha 2 ⟨N.early,N.late⟩
    rw [N.at_mid]
    have ht := N.tap
    have hz := N.height
    change u*γ*t*(1/z^2/t+0)=u*(γ/z^2+e)
    rw [h,add_zero,add_zero]
    field_simp
  have he : reach w t=r := by rw [← N.mid,N.finish,h]
  rw [he]
  exact N.roll.all_held ha 2

lemma contact₀ (ha : 0<a) : contact (N.law ha) r 0 (leg₁ x y b z o w t l V) g₀
    (j₀ o w τ t b l β) :=
  N.pay₀.at_start N.run (N.held₀ ha) (by rw [N.launch,Hub.own])
lemma contact₁ (ha : 0<a) : contact (N.law ha) r 1 (leg₁ x y b z o w t l V) (g₁ x y) 0 :=
  (Share.zero (fun u _ => N.own_y u) N.run.order).contact N.run (N.held₁ ha) le_rfl
    (fun u _ => N.own_y u)
lemma contact₂ (ha : 0<a) : contact (N.law ha) r 2 (leg₁ x y b z o w t l V) (g₂ z)
    (j₂ b l β) := by
  apply N.pay₂.contact N.run (N.held₂ ha) N.late
  intro u hu
  rw [way₁,join_left hu.2,N.last_proj]
end EastLaw

end PL01.Family.TwoQuery.Pattern
