import Papers.BowFlip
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

lemma endpoint (hw : 0<w) :
    O.C.Z D w (O.C.time w)=(-(d+e*r)*(M O.C.z*w)) • D.e+(r*O.σ*(M O.C.z*w)) • D.u := by
  have ht : O.C.Z D w (O.C.time w)+d • O.C.g D w= -O.C.g (O.C.nextAxes D) (r*w) := by
    rw [O.C.Z_end D hw,O.proj,Pattern.T,Pattern.N,O.C.ang_end hw,O.C.next_g]
    module
  rw [eq_sub_of_add_eq ht]
  simp only [Pattern.g,Pattern.nextAxes,Axes.flip,Axes.T,O.angle,σ]
  module

lemma dest (hw : 0<w) :
    O.ξ D w (O.C.time w)=(d+e*r)*(M O.C.z*w) ∧
    O.υ D w (O.C.time w)=r*O.σ*(M O.C.z*w) := by
  rw [ξ,υ,Pattern.X,O.endpoint D hw]
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,D.en,D.un,D.eu,
    real_inner_comm D.e D.u]
  constructor <;> ring

lemma flip_end (hw : 0<w) :
    O.μ D w (O.C.time w)=(r+e*d)*(M O.C.z*w) ∧
    O.ν D w (O.C.time w)= -(d*O.σ*(M O.C.z*w)) := by
  rw [μ,ν,(O.dest D hw).1,(O.dest D hw).2]
  constructor
  · linarith only [congrArg (fun x => r*(M O.C.z*w)*x) O.sumsq]
  ring

lemma secant (hw : 0<w) (ht : t∈Icc 0 (O.C.time w)) :
    O.υ D w t ≤ O.c*O.ξ D w t := by
  have he : r*O.σ*(M O.C.z*w)=O.c*((d+e*r)*(M O.C.z*w)) := by
    rw [← mul_assoc O.c,c,div_mul_cancel₀ _ O.α_pos.ne']
  have h0 := O.origin D hw
  simpa only [fromLeft,h0.1,h0.2,sub_zero] using
    (O.fromLeft D hw).secant ht (c:=O.c)
      (by dsimp only [fromLeft];rw [(O.dest D hw).1,(O.dest D hw).2,h0.1,h0.2,sub_zero,sub_zero,he])

lemma bBend (hw : 0<w) (ht : t∈Icc 0 (O.C.time w)) :
    O.curv w*((r+e*d)*(M O.C.z*w)-O.μ D w t)^2 ≤
      2*(d*O.σ*(M O.C.z*w)+O.ν D w t-O.C.z*((r+e*d)*(M O.C.z*w)-O.μ D w t)) := by
  have h := (O.fromRight D hw).parabola (right_mem_Icc.mpr (O.C.time_pos hw).le) ht
  rw [rightSlope] at h
  dsimp only [fromRight] at h
  rw [(O.flip_end D hw).1,(O.flip_end D hw).2] at h
  linarith only [h]

lemma ends (hw : 0<w) (ht : t∈Icc 0 (O.C.time w)) :
    0≤O.ξ D w t ∧ O.μ D w t≤(r+e*d)*(M O.C.z*w) := by
  have hh := (O.fromLeft D hw).xmono.monotoneOn
    (left_mem_Icc.mpr (O.C.time_pos hw).le) ht ht.1
  have hl := (O.fromRight D hw).xmono.monotoneOn ht
    (right_mem_Icc.mpr (O.C.time_pos hw).le) ht.2
  rw [← (O.origin D hw).1,← (O.flip_end D hw).1]
  exact ⟨hh,hl⟩

lemma chord (O : Orbit κ κ' b d r h e) : O.C.z<O.chordRatio := by
  have hh := O.bBend axes one_pos (left_mem_Icc.mpr (O.C.time_pos one_pos).le)
  rw [μ,ν,(O.origin axes one_pos).1,(O.origin axes one_pos).2] at hh
  have hp := O.β_pos
  have hm := Mpos O.C.z
  have ht := mul_pos (O.curv_pos one_pos) (sq_pos_of_pos (mul_pos hp hm))
  rw [chordRatio,lt_div_iff₀ hp]
  apply lt_of_mul_lt_mul_right _ hm.le
  linarith only [hh,ht]

end Orbit

end Relative.ScalePath
end PL01.Family
