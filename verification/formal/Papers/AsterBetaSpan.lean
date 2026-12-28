import Papers.AsterArcSpan
import Papers.AsterBetaPos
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

lemma pair_span (ha : 0<a) (P : Law a) (d : ℝ) :
    (pairB x b z o w τ t u γ).Z∈Coin.visible P (N.law ha) d (V/r) := by
  have h : 0<(pairB x b z o w τ t u γ).D 1 := one_div_pos.mpr (sq_pos_of_pos N.side)
  have he : (pairB x b z o w τ t u γ).lo<(pairB x b z o w τ t u γ).hi := by rw [N.startA]; exact N.rise
  have hk : (pairB x b z o w τ t u γ).hi≤r := N.late
  exact (N.roll.sees ha P d N.pair_ready N.startA.ge hk h he
    (fun _ ht => glue_l _ _ ht.2.le) (fun _ ht => glue_l _ _ ht.2.le)).2
lemma tail_span (ha : 0<a) (P : Law a) (d : ℝ) (hβ : β<l) :
    (tailB x b z o t l β u γ).D∈Coin.visible P (N.law ha) d (V/r) := by
  have h : 0<(tailB x b z o t l β u γ).D 1 := one_div_pos.mpr (sq_pos_of_pos N.side)
  have he : (tailB x b z o t l β u γ).lo<(tailB x b z o t l β u γ).hi := reach_decreasing N.side N.tail hβ
  have hk : V≤(tailB x b z o t l β u γ).lo := N.early.trans_eq N.switch
  exact (N.roll.sees ha P d N.tail_ready hk N.finishB.le h he
    (fun _ ht => glue_r N.duo.joint (N.switch.le.trans ht.1.le))
    (fun _ ht => glue_r N.duo.thick (N.switch.le.trans ht.1.le))).1
lemma first_dir (ha : 0<a) (P : Law a) (d : ℝ) :
    Coin.unit0-(x/b^2) • Coin.unit1∈Coin.visible P (N.law ha) d (V/r) := by
  have ho := N.front
  have hb := N.side
  have h : o • (pairB x b z o w τ t u γ).Z=Coin.unit0-(x/b^2) • Coin.unit1 := by
    ext i; fin_cases i <;> simp [pairB,Coin.unit0,Coin.unit1] <;> field_simp
  rw [← h]
  exact (Coin.visible ..).smul_mem o (N.pair_span ha P d)
lemma last_dir (ha : 0<a) (P : Law a) (d : ℝ) (hβ : β<l) :
    Coin.unit1∈Coin.visible P (N.law ha) d (V/r) := by
  have hb := N.side
  have h : b^2 • (tailB x b z o t l β u γ).D=Coin.unit1 := by
    ext i;fin_cases i <;> simp [tailB,Coin.unit1]
    field_simp
  rw [← h]
  exact (Coin.visible ..).smul_mem _ (N.tail_span ha P d hβ)
end EastLaw

end PL01.Family.TwoQuery.Pattern
