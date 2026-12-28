import Papers.AsterStart
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
namespace Ramp
variable (M : Ramp s u f)
include M

lemma bot : Tendsto M.cdf atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot s] with t ht using (cum_before ht _ _).symm
lemma top : Tendsto M.cdf atTop (𝓝 u) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht using (M.after ht).symm
lemma left_zero (h : x≤ s) : leftLim M.cdf x=0 := by
  apply leftLim_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (cum_before (lt_of_lt_of_le ht h) _ _).symm
lemma left_at (h : x∈Ioc s 1) : leftLim M.cdf x=f x := by
  apply leftLim_eq_of_tendsto
  have hc := (M.cont x ⟨h.1.le,h.2⟩).mono_of_mem_nhdsWithin (s:=Iio x)
    (mem_of_superset (Ioo_mem_nhdsLT h.1)
      (fun _ ht => show _∈Icc s 1 from ⟨ht.1.le,ht.2.le.trans h.2⟩))
  apply hc.tendsto.congr'
  filter_upwards [Ioo_mem_nhdsLT h.1] with t ht
  exact (cum_middle ⟨ht.1.le,ht.2.trans_le h.2⟩ u f).symm
lemma mass : M.cdf.measure univ=ENNReal.ofReal u := by
  rw [M.cdf.measure_univ M.bot M.top,sub_zero]
lemma outside : M.cdf.measure (Iio s)=0 := by
  rw [M.cdf.measure_Iio M.bot,M.left_zero le_rfl,sub_self,ENNReal.ofReal_zero]
lemma ae_ge : ∀ᵐ t ∂M.cdf.measure,s≤ t := by
  simp only [ae_iff,not_le]
  exact M.outside
lemma ae_le (hx : M.cdf x=u) : ∀ᵐ t ∂M.cdf.measure,t≤x := by
  simp only [ae_iff,not_le]
  change M.cdf.measure (Ioi x)=0
  rw [M.cdf.measure_Ioi M.top,hx,sub_self,ENNReal.ofReal_zero]
lemma bounded : ∀ᵐ t ∂M.cdf.measure,t∈Icc s 1 :=
  M.ae_ge.and (M.ae_le (M.after le_rfl))
end Ramp

def Ramp.make (M : Ramp s u f) : Weight where
  μ := M.cdf.measure
  finite := M.cdf.isFiniteMeasure M.bot M.top
  range := M.bounded.mono (fun _ ht => ⟨M.bounds.1.trans ht.1,ht.2⟩)

end PL01.Family.TwoQuery.Pattern
