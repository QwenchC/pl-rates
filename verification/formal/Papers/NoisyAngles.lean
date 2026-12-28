import Papers.OptimalOrbit
import Papers.TiltAngle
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

def σ := sin O.C.sumAng

lemma clear : O.C.Δ=0 := (mul_eq_zero.mp O.C.flat).resolve_left O.hz.ne'
lemma proj : O.C.P=r := by simpa only [O.clear,add_zero] using O.C.end₁.symm
lemma last : O.C.ρ=r := by rw [O.C.end₂,O.clear,mul_zero,add_zero]
lemma range : O.C.sumAng ∈ Ioc 0 (π/2) := by
  have h0 : 0<O.C.sumAng := add_pos_of_pos_of_nonneg O.C.angle_pos (arctan_nonneg.mpr O.C.base)
  have h1 : O.C.sumAng<π := by
    unfold Pattern.sumAng;linarith only [O.C.angle',arctan_lt_pi_div_two O.C.z]
  refine ⟨h0,?_⟩
  by_contra! h
  have hu := Real.strictAntiOn_cos
    (show π/2∈Icc (0:ℝ) π by constructor <;> linarith [pi_pos])
    (show O.C.sumAng∈Icc 0 π from ⟨h0.le,h1.le⟩) h
  rw [O.angle,cos_pi_div_two] at hu
  exact O.he.not_gt hu
lemma spos : 0<O.σ := Real.sin_pos_of_pos_of_lt_pi O.range.1
  (O.range.2.trans_lt (by linarith [pi_pos]))
lemma sumsq : O.σ^2+e^2=1 := by simpa only [O.angle,σ] using sin_sq_add_cos_sq O.C.sumAng
lemma zlt : O.C.z<1 := by
  have ha := O.range.2
  unfold Pattern.sumAng at ha
  apply arctan_strictMono.lt_iff_lt.mp
  rw [arctan_one]
  linarith only [ha,O.C.angle_gt]

lemma cos_id : M O.C.z*cos (Family.angle κ' O.C.z O.C.v)=e+O.σ*O.C.z := by
  have ha : Family.angle κ' O.C.z O.C.v=O.C.sumAng-arctan O.C.z := by
    rw [Pattern.sumAng,add_sub_cancel_right]
  rw [ha,cos_sub,O.angle,cos_arctan,sin_arctan]
  unfold M σ
  field_simp

lemma sin_id : M O.C.z*sin (Family.angle κ' O.C.z O.C.v)=O.σ-e*O.C.z := by
  have ha : Family.angle κ' O.C.z O.C.v=O.C.sumAng-arctan O.C.z := by
    rw [Pattern.sumAng,add_sub_cancel_right]
  rw [ha,sin_sub,O.angle,cos_arctan,sin_arctan]
  unfold M σ
  field_simp

lemma stat₁ : k κ' d*(e+O.σ*O.C.z)=r-κ.m*(r-h*e) := by
  have ha := O.C.coord₁
  rw [mul_assoc,O.cos_id,O.proj,O.last,O.L.m] at ha
  rw [← O.pay,k,O.L.m]
  linarith only [ha]

lemma stat₂ : k κ' d*(O.σ-e*O.C.z)=r*O.C.v+κ.m*(O.C.z*(r-h*e)) := by
  have ha := O.C.coord₂
  rw [mul_assoc,O.sin_id,O.last,O.L.m] at ha
  rw [← O.pay,k,O.L.m]
  linarith only [ha]

include O in
lemma k_eq : k κ' d=1+κ.m*(h-1) := by
  unfold k
  rw [O.L.m]
  linarith only [congrArg (fun t => κ.m*t) O.step]

lemma stat₃ : k κ' d*O.σ*O.C.z=κ.n*(r-e) := by
  have ha := O.stat₁
  rw [O.k_eq] at ha ⊢
  unfold Param.n
  linarith only [ha]

end Orbit

end Relative.ScalePath
end PL01.Family
