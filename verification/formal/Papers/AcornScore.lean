import Papers.AcornOutputs
import Papers.SpruceMatch
import Papers.ProfileEnd
import Papers.RaftResult
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

lemma poly_eq (t : ℝ) : t^4*returnQ.value.eval t=Profile.qterm t := by
  norm_num [returnQ,Pack.value,Seven.map,Seven.eval,Pack.scale,Pack.bot,Row.read,Pack.c,
    Profile.qterm,Profile.c₀,Real.arctan_one]
  ring

lemma last_part {t : ℝ} (ht : t∈Ioc (0:ℝ) (1/2)) : 1-t∈partI (1/2) 1 := by
  obtain ⟨h₁,h₂⟩ := ht
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

lemma upper_eq {t : ℝ} (ht : t∈Ioc (0:ℝ) (1/2)) : chosen (1-t)=Upper.shape t := by
  rw [lastMatch (last_part ht),sub_sub_cancel]

/-- The exact objective at p = 1 - t, through degree ten. -/
theorem endpoint : Profile.EndSeries objective := by
  have h := (isBigO_refl (fun t : ℝ => t^4) Profile.right).mul
    (score_series.2.mono nhdsWithin_le_nhds)
  unfold Profile.EndSeries
  refine h.congr' ?_ (Eventually.of_forall (fun _ => by ring))
  filter_upwards [Profile.small] with t ht
  rw [objective,upper_eq ht.1,Upper.recovery ht.1,mul_sub,poly_eq]

theorem relative :
    (fun t => Profile.gain objective (1-t)-Profile.benefit t)
      =O[Profile.right] (fun t : ℝ => t^7) :=
  Profile.gain_series endpoint

theorem leading :
    (fun t => Profile.gain objective (1-t)-π^2/64*t^4)
      =O[Profile.right] (fun t : ℝ => t^6) :=
  Profile.leading_gain endpoint

end PL01.Family.TwoQuery.Slate.Expansion
