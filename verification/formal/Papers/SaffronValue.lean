import Papers.SaffronSteady
import Papers.SaffronDesign
import Papers.PollenLarge
import Papers.WashValues
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield.Check
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Seeds
variable {q : Data} {ε ξ ω p c x y : ℝ}

theorem Checked.game (h : Checked q ε) (hp : p=ε/(1+ε)) :
    1-ε*q.cost ≤ full p := by
  have ht : Tendsto (fun z : ℝ => 1-ε*(q.cost+30*z)-2*z^2)
      (𝓝[>] 0) (𝓝 (1-ε*q.cost)) := by
    have hc : Continuous (fun z : ℝ => 1-ε*(q.cost+30*z)-2*z^2) := by fun_prop
    simpa only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),sub_zero]
      using hc.continuousWithinAt (s:=Ioi 0) (x:=0) |>.tendsto
  apply le_of_tendsto ht
  filter_upwards [h.eventual] with ξ hh
  obtain ⟨ω,hω⟩ := hh
  obtain ⟨d,hd⟩ := Haven.universal hω hp
  exact (le_csInf ⟨1,entry p d⟩ hd).trans (full_dim p d)

theorem Input.value (h : Input p c x) : x < Seeds.Interval.Table.scale p (full p) := by
  have ht := Seeds.Interval.Table.eta_data h.hp h.hl
  have hr := ht.2.2
  rw [ht.2.1] at hr
  have hy := h.bound
  rw [←expression h.hp] at hy
  exact hy.trans_le (Seeds.Interval.Table.scale_mono h.hp (h.speed.game hr))

end PL01.Family.Coin.Trails.Arc.Shield.Check
