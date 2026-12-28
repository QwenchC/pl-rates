import Papers.AcornScore
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {P Q R : Seven ℝ} {f g h : ℝ → ℝ} {x t : ℝ}

open Profile
lemma Along.linear (H : Along f P) :
    (fun t => f t-(P.a0+P.a1*t)) =O[right] (fun t : ℝ => t^2) := by
  have h : (fun t : ℝ => t^7) =O[right] (fun t : ℝ => t^2) :=
    from_factor (g:=fun t => t^5) (by fun_prop) (fun t => by ring)
  have k : (fun t => P.eval t-(P.a0+P.a1*t)) =O[right] (fun t : ℝ => t^2) :=
    from_factor (g:=fun t => P.a2+P.a3*t+P.a4*t^2+P.a5*t^3+P.a6*t^4)
      (by fun_prop) (fun t => by unfold Seven.eval;ring)
  exact (((H.2.mono nhdsWithin_le_nhds).trans h).add k).congr (fun _ => by ring) (fun _ => rfl)

lemma lstep : steps.value.a0=0 ∧ steps.value.a1=c₀^2/4 := by
  norm_num [steps,Pack.value,Seven.map,Pack.scale,Pack.bot,Row.read,Pack.c,
    c₀,Real.arctan_one]
  ring

lemma lcarry : carry.value.a0=c₀^4/2 ∧ carry.value.a1=0 := by
  norm_num [carry,Pack.value,Seven.map,Pack.scale,Pack.bot,Row.read,Pack.c,
    c₀,Real.arctan_one]
  ring

lemma divided :
    (fun t => (Upper.atE Upper.path t).sep/(1-t)-c₀^2/4*t)
      =O[right] (fun t : ℝ => t^2) := by
  have h := sep_series.linear
  simp only [lstep.1,lstep.2,zero_add] at h
  have g : ContinuousAt (fun t : ℝ => (1-t)⁻¹) 0 :=
    (continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)
  have k := (isBigO_refl (fun t : ℝ => t^2) right).const_mul_left (c₀^2/4)
  refine ((h.add k).mul (g.continuousWithinAt (s:=Ioi 0) |>.tendsto.isBigO_one ℝ)).congr'
    ?_ (Eventually.of_forall (fun _ => mul_one _))
  filter_upwards [small] with t ht
  have hm : 0<1-t := by linarith [ht.1.2]
  field_simp
  ring

end PL01.Family.TwoQuery.Slate.Expansion
