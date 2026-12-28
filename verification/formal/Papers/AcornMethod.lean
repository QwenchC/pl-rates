import Papers.AcornVector
import Papers.AcornLinear
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

open Profile

lemma split {t : ℝ} (ht : t∈Ioc (0:ℝ) (1/2)) :
    firstStep (1-t)-nextStep (1-t)=t^3*((Upper.atE Upper.path t).sep/(1-t)) := by
  rw [separation_eq (last_part ht).2,upper_eq ht]
  have hs : (1-t)/t*(Upper.shape t).separation=t^2*(Upper.atE Upper.path t).sep :=
    (Upper.good ht).separation
  have hm : 0<1-t := by linarith [ht.2]
  have hp := ht.1
  field_simp at hs ⊢
  exact hs

lemma hold {t : ℝ} (ht : t∈Ioc (0:ℝ) (1/2)) :
    retained (1-t)=t^5*scaledCarry (Upper.atE Upper.path t) := by
  rw [retained_eq (last_part ht).2,upper_eq ht]
  exact rescaled (Upper.good ht)

/-- Difference between the two prescribed step lengths. -/
theorem step_expansion :
    (fun t => firstStep (1-t)-nextStep (1-t)-c₀^2/4*t^4) =O[right] (fun t : ℝ => t^5) := by
  refine ((isBigO_refl (fun t : ℝ => t^3) right).mul divided).congr'
    ?_ (Eventually.of_forall (fun _ => by ring))
  filter_upwards [small] with t ht
  rw [split ht.1]
  ring

/-- The contribution of the first gradient to the second update. -/
theorem retained_expansion :
    (fun t => retained (1-t)-c₀^4/2*t^5) =O[right] (fun t : ℝ => t^7) := by
  have h := hold_series.linear
  simp only [lcarry.1,lcarry.2,zero_mul,add_zero] at h
  refine ((isBigO_refl (fun t : ℝ => t^5) right).mul h).congr'
    ?_ (Eventually.of_forall (fun _ => by ring))
  filter_upwards [small] with t ht
  rw [hold ht.1]
  ring

end PL01.Family.TwoQuery.Slate.Expansion
