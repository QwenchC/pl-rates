import Papers.SaffronTest
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield.Check
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Seeds
variable {q : Data} {ε ξ ω p c x y : ℝ}

lemma Pass.stable (h : Pass q ε 0) :
    ∀ᶠ ξ in 𝓝 (0:ℝ), Pass q ε ξ := by
  have hh : Continuous (Hmin q) := by unfold Hmin; fun_prop
  have hl : Continuous (firstLevel q ε) := by unfold firstLevel Trails.level; fun_prop
  have hd : Continuous (dot q) := by unfold dot; fun_prop
  have hu : Continuous (dur q ε) := by unfold dur; fun_prop
  have hs : Continuous (charge q) := by unfold charge; fun_prop
  have hv : ContinuousAt (spend q ε) 0 := by
    have ht : 0 < firstLevel q ε 0 := lt_trans (by norm_num) h.level
    have hm := h.d
    have h0 : (2:ℝ)*firstLevel q ε 0*dot q 0 ≠ 0 := by positivity
    unfold spend
    fun_prop
  have hs₁ := (hu.mul hh).continuousAt (x:=0)
  have hs₂ := ((continuous_const (y:=(2:ℝ))).mul hl).mul hd
  filter_upwards [hh.continuousAt.eventually (lt_mem_nhds h.h),
    hl.continuousAt.eventually (lt_mem_nhds h.level),
    hd.continuousAt.eventually (lt_mem_nhds h.d),
    hu.continuousAt.eventually (gt_mem_nhds h.time),
    hs₁.eventually_lt hs₂.continuousAt h.side,
    hv.eventually_lt hu.continuousAt h.speed] with ξ hm he hx ht hy hz
  exact ⟨hm,he,hx,ht,hy,hz⟩

lemma Checked.eventual (h : Checked q ε) :
    ∀ᶠ ξ in 𝓝[>] (0:ℝ), ∃ ω, Permit q ε ξ ω := by
  filter_upwards [h.pass.stable.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000))] with ξ hh hp hb
  exact hh.permit h ⟨hp,le_of_lt hb⟩

end PL01.Family.Coin.Trails.Arc.Shield.Check
