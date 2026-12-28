import Papers.AcornScore
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

open Profile

/-- Through the leading term of the absolute gain. -/
theorem absolute :
    (fun t => Profile.root (1-t)^4-objective (1-t)-c₀^6/4*t^8) =O[right] (fun t : ℝ => t^10) := by
  let b := fun t : ℝ => c₀^3/3-c₀^5*t^2/5+c₀^5*t^3/3
  have ha (t : ℝ) : Profile.approx t=c₀*t+b t*t^4 := by unfold Profile.approx b;ring
  have hh : (fun t => Profile.approx t^4-qterm t-c₀^6/4*t^8) =O[right] (fun t : ℝ => t^10) := by
    apply from_factor (g:=fun t : ℝ =>
      4*c₀^8/3+6*c₀^2*b t^2+4*c₀*b t^3*t^3+b t^4*t^6-(13*c₀^8-c₀^10)/4)
      (by unfold b;fun_prop)
    intro t
    rw [ha]
    unfold b qterm
    ring
  have hn : (fun t : ℝ => t^11) =O[right] (fun t : ℝ => t^10) :=
    from_factor (g:=fun t => t) continuous_id (by intro;ring)
  exact (((power_series.sub endpoint).trans hn).add hh).congr
    (fun t => by unfold zed;ring) (fun _ => rfl)

end PL01.Family.TwoQuery.Slate.Expansion
