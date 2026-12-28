import Papers.ShoalSum
import Papers.ShoalSelection
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {P : E →L[ℝ] G} {z₀ : E}

lemma op_lower {P : E →L[ℝ] ℝ} (x : E) (h : ‖P‖≤a) :
    -(a*‖x‖)≤P x :=
  (abs_le.mp (show |P x|≤a*‖x‖ from (P.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)))).1

lemma tangent_sum {f : E → ℝ} {L : E → E →L[ℝ] ℝ} {X Y : E}
    {D : E →L[ℝ] E →L[ℝ] ℝ}
    (hs : ∀ u v : ℝ, 0≤u → u≤v → v≤1 →
      f (X+u • Y)-f (X+v • Y)≤L (X+v • Y) ((u-v) • Y))
    (hl : ∀ v∈Set.Icc (0:ℝ) 1, ‖L (X+v • Y)-L X-D (v • Y)‖≤ε*‖v • Y‖) :
    L X Y+(D Y Y-ε*‖Y‖^2)/2≤f (X+Y)-f X := by
  have h₁ (u v : ℝ) (hu : 0≤u) (hv : u≤v) (he : v≤1) :
      (v-u)*(L X Y+(D Y Y-ε*‖Y‖^2)*v)≤f (X+v • Y)-f (X+u • Y) := by
    have e := hs u v hu hv he
    have g := op_lower Y (hl v ⟨hu.trans hv,he⟩)
    rw [map_smul,smul_eq_mul] at e
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hu.trans hv),map_smul,
      sub_apply,sub_apply,
      smul_apply,smul_eq_mul] at g
    have hp := sub_nonneg.mpr hv
    linear_combination e+(v-u)*g
  simpa only [one_smul,zero_smul,add_zero] using sum_linear
    (f:=fun t => f (X+t • Y)) (a:=L X Y) (b:=D Y Y-ε*‖Y‖^2) h₁

lemma strict_ball {L : E → G} {D : E →L[ℝ] G} (h : HasStrictFDerivAt L D z₀)
    (he : 0<ε) : ∃ r>0, ∀ x∈ball z₀ r, ∀ y∈ball z₀ r,
      ‖L y-L x-D (y-x)‖≤ε*‖y-x‖ := by
  have he' := h.isLittleO.def he
  rw [nhds_prod_eq] at he'
  obtain ⟨U,hu,V,hv,h⟩ := Filter.mem_prod_iff.mp he'
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hu hv)
  exact ⟨r,hr,fun x hx y hy => h (show (y,x)∈U ×ˢ V from ⟨(hsub hy).1,(hsub hx).2⟩)⟩

end PL01.Family.Coin.Fixed.Core.Star
