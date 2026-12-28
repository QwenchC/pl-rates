import Papers.BackAngle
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

lemma vDer (hw : 0 < w) :
    HasDerivAt (O.vel D w) ((κ'.A*M O.C.z/(O.C.v*r*w)) • O.unitLink D) 0 := by
  have hh : O.backTime w 0 ∈ Ioc (0:ℝ) (O.core.time w) := by
    rw [backZero];exact ⟨O.core.time_pos hw,le_rfl⟩
  have hd := ((O.core.Tder D hw hh).scomp 0 (O.timeDer w 0)).const_smul (-M O.C.z)
  convert hd using 1 <;> try rfl
  rw [backZero,Pattern.B_end _ hw,Pattern.N,O.fin_angle hw]
  have hn := D.flip_N O.C.sumAng (arctan O.C.z)
  rw [← neg_eq_iff_eq_neg.mpr hn,Axes.N,sin_arctan,cos_arctan]
  have hp : O.core.v=O.C.v := O.end_param.symm
  have hr : O.core.ρ=r := O.rate.symm
  rw [hp,hr]
  have h := Mpos O.C.z
  simp only [unitLink,pivot,ver,hor,Pattern.basis,Pattern.nextAxes]
  unfold M at *
  match_scalars <;> field_simp

lemma perpVel (hw : 0 < w) : ⟪O.unitLink D,O.vel D w 0⟫=0 := by
  rw [O.vZero D hw,unitLink,inner_add_left,inner_sub_right,inner_sub_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,(O.pivot D).en,(O.pivot D).un,(O.pivot D).eu,real_inner_comm,(O.pivot D).eu]
  ring

lemma acc (hw : 0 < w) :
    (k κ' d*O.σ*(M O.C.z*w)/b)*
      ⟪O.unitLink D, (κ'.A*M O.C.z/(O.C.v*r*w)) • O.unitLink D⟫=O.costB := by
  have hu : ‖O.unitLink D‖^2=1+(O.C.z)^2 := by
    rw [unitLink,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_right,(O.pivot D).eu,(O.pivot D).en,(O.pivot D).un];ring
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
  apply mul_left_cancel₀ O.L.pos.ne'
  rw [← O.B_cost,← O.B_alt hw,curv,O.C.B_end hw,O.last,← Msq]
  have hb := O.L.pos
  field_simp

lemma project {f : ℝ → E} {v : E} (h : HasDerivAt f v s) :
    HasDerivAt (fun t => ⟪O.unitLink D,f t⟫) ⟪O.unitLink D,v⟫ s := by
  have hh := (hasDerivAt_const s (O.unitLink D)).inner ℝ h
  rw [inner_zero_left,add_zero] at hh
  exact hh

lemma second (hw : 0 < w) :
    Tendsto (fun s => 2*((k κ' d*O.σ*(M O.C.z*w)/b))*⟪O.unitLink D,O.past D w s⟫/s^2)
      (𝓝[>] 0) (𝓝 O.costB) := by
  let K := (k κ' d*O.σ*(M O.C.z*w)/b)
  let f := fun s => 2*K*⟪O.unitLink D,O.past D w s⟫
  let f' := fun s => 2*K*⟪O.unitLink D,O.vel D w s⟫
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), HasDerivAt f (f' s) s := by
    filter_upwards [O.back_eventually hw] with s hs
    exact (O.project D (O.pastDer D hw hs)).const_mul _
  have h : HasDerivAt f 0 0 := by
    have hh := (O.project D (O.initial D hw)).const_mul (2*K)
    rw [← O.vZero D hw,O.perpVel D hw,mul_zero] at hh
    exact hh
  apply HasDerivAt.lhopital_zero_nhdsGT (g':=fun s => 2*s) he
  · exact Eventually.of_forall (fun s => by convert (hasDerivAt_id' s).pow 2 using 1 <;> first | rfl | simp)
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    positivity
  · simpa only [f,pastZero,inner_zero_right,mul_zero] using
      h.continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto
  · simpa using (show ContinuousWithinAt (fun s : ℝ => s^2) (Ioi 0) 0 by fun_prop).tendsto
  · have hd := (O.project D (O.vDer D hw)).const_mul K
    rw [show K= (k κ' d*O.σ*(M O.C.z*w)/b) from rfl,O.acc D hw] at hd
    apply hd.tendsto_slope_zero_right.congr'
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    dsimp only [f',K]
    rw [zero_add,O.perpVel D hw,smul_eq_mul]
    field_simp
    ring

end Orbit

end Relative.ScalePath
end PL01.Family
