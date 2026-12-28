import Papers.PairedCaps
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

variable (w β a : ℝ)
def alt := O.c*β-(O.c-O.C.z)

def mixV (s : ℝ) :=
  (1-(1-β)/a*s) • (s⁻¹ • O.past D w s)+(1-β) • ((O.pivot D).u-O.c • (O.pivot D).e)

def mixL (s : ℝ) :=
  (1-(1-β)/a*s)*(2*((k κ' d*O.σ*(M O.C.z*w)/b))*⟪O.unitLink D,O.past D w s⟫/s^2)

lemma limiting (hw : 0 < w) :
    Tendsto (fun s => O.mixL D w β a s+‖O.alt β • (O.pivot D).e-O.mixV D w β a s‖^2-
      κ.m*‖O.mixV D w β a s‖^2) (𝓝[>] 0) (𝓝 (O.costB+κ.n*β^2-κ.m*(O.alt β)^2)) := by
  have h1 : Tendsto (fun s => 1-(1-β)/a*s) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using (show ContinuousWithinAt (fun s => 1-(1-β)/a*s) (Ioi 0) 0 by fun_prop).tendsto
  have h2 : Tendsto (O.mixV D w β a) (𝓝[>] 0) (𝓝 (O.alt β • (O.pivot D).e+(-β) • (O.pivot D).u)) := by
    have hv := (h1.smul (O.first D hw)).add (tendsto_const_nhds
      (x:=(1-β) • ((O.pivot D).u-O.c • (O.pivot D).e)))
    rw [one_smul,show O.C.z • (O.pivot D).e-(O.pivot D).u+(1-β) • ((O.pivot D).u-O.c • (O.pivot D).e)=
        O.alt β • (O.pivot D).e+(-β) • (O.pivot D).u by unfold alt;module] at hv
    exact hv
  have h3 := (h1.mul (O.second D hw)).add
    (((tendsto_const_nhds (x:=O.alt β • (O.pivot D).e)).sub h2).norm.pow 2)
  have h4 := h3.sub ((tendsto_const_nhds (x:=κ.m)).mul (h2.norm.pow 2))
  rw [one_mul,show O.alt β • (O.pivot D).e-(O.alt β • (O.pivot D).e+(-β) • (O.pivot D).u)=β • (O.pivot D).u by module,
    axes_sq (O.pivot D).en (O.pivot D).un (O.pivot D).eu,norm_smul,Real.norm_eq_abs,(O.pivot D).un,mul_one,sq_abs,neg_sq] at h4
  rw [Param.n,show O.costB+(1-κ.m)*β^2-κ.m*(O.alt β)^2=
    O.costB+β^2-κ.m*((O.alt β)^2+β^2) by ring]
  exact h4

lemma mixEq (ha : 0 < a) (hs : 0 < s) :
    (1-(1-β)/a*s) • O.past D w s+((1-β)/a*s) • a • ((O.pivot D).u-O.c • (O.pivot D).e)=
      s • O.mixV D w β a s := by
  unfold mixV
  match_scalars <;> field_simp

lemma mixHeight (hs : 0 < s) :
    (1-(1-β)/a*s)*(2*((k κ' d*O.σ*(M O.C.z*w)/b))*⟪O.unitLink D,O.past D w s⟫)
      +((1-β)/a*s)*0=s^2*O.mixL D w β a s := by
  rw [mul_zero,add_zero]
  unfold mixL
  field_simp

end Orbit

end Relative.ScalePath
end PL01.Family
