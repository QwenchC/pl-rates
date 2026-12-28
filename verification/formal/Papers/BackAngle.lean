import Papers.ReadAxes
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)

def backTime (w s : ℝ) := O.core.time w-M O.C.z*s
def past (w s : ℝ) := O.core.Z D w (O.backTime w s)-O.core.Z D w (O.core.time w)
def vel (w s : ℝ) := (-M O.C.z) • O.core.T D w (O.backTime w s)
def unitLink := (O.pivot D).e+O.C.z • (O.pivot D).u

lemma back_eventually (hw : 0 < w) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), O.backTime w s ∈ Ioc (0:ℝ) (O.core.time w) := by
  have hp : Tendsto (O.backTime w) (𝓝[>] 0) (𝓝 (O.core.time w)) := by
    have h : Continuous (O.backTime w) := by unfold backTime;fun_prop
    simpa only [backTime,mul_zero,sub_zero] using h.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  filter_upwards [hp.eventually (lt_mem_nhds (O.core.time_pos hw)),self_mem_nhdsWithin] with s hs ht
  exact ⟨hs,sub_le_self _ (mul_nonneg (Mpos _).le (le_of_lt ht))⟩

lemma timeDer (w s : ℝ) : HasDerivAt (O.backTime w) (-M O.C.z) s := by
  convert (((hasDerivAt_id' s).const_mul (M O.C.z)).const_sub (O.core.time w)) using 1 <;> first | rfl | ring

lemma pastDer (hw : 0 < w) (hs : O.backTime w s ∈ Ioc (0:ℝ) (O.core.time w)) :
    HasDerivAt (O.past D w) (O.vel D w s) s :=
  ((O.core.Zder D hw hs).scomp s (O.timeDer w s)).sub_const _

lemma backZero (w : ℝ) : O.backTime w 0 = O.core.time w := by simp [backTime]

lemma pastZero (w : ℝ) : O.past D w 0 = 0 := by simp [past,backZero]

lemma fin_angle (hw : 0<w) :
    O.core.ang w (O.core.time w)=O.C.sumAng-arctan O.C.z := by
  rw [Pattern.ang_end _ hw,← O.turn_core, Pattern.sumAng]
  exact (add_sub_cancel_right _ _).symm

lemma vZero (hw : 0 < w) : O.vel D w 0 = O.C.z • (O.pivot D).e-(O.pivot D).u := by
  rw [vel,backZero,Pattern.T,O.fin_angle hw,← D.flip_T,Axes.T,cos_arctan,sin_arctan]
  have h := Mpos O.C.z
  simp only [pivot,ver,hor,Pattern.basis,Pattern.nextAxes]
  unfold M at *
  match_scalars <;> field_simp

lemma initial (hw : 0 < w) :
    HasDerivAt (O.past D w) (O.C.z • (O.pivot D).e-(O.pivot D).u) 0 := by
  rw [← O.vZero D hw]
  exact O.pastDer D hw (by rw [backZero];exact ⟨O.core.time_pos hw,le_rfl⟩)

lemma first (hw : 0 < w) :
    Tendsto (fun s => s⁻¹ • O.past D w s) (𝓝[>] 0) (𝓝 (O.C.z • (O.pivot D).e-(O.pivot D).u)) := by
  simpa only [zero_add,pastZero,sub_zero] using (O.initial D hw).tendsto_slope_zero_right


end Orbit

end Relative.ScalePath
end PL01.Family
