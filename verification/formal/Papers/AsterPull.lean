import Papers.AsterMass
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}

lemma clock_le (hr : 0<r) (ht : t∈Icc (s/r) 1) : r*t∈Icc s r := by
  rw [mem_Icc, mul_comm]
  exact ⟨(div_le_iff₀ hr).mp ht.1,mul_le_of_le_one_left hr.le ht.2⟩
lemma clock_lt (hr : 0<r) (ht : t∈Ioc (s/r) 1) : r*t∈Ioc s r := by
  rw [mem_Ioc, mul_comm]
  exact ⟨(div_lt_iff₀ hr).mp ht.1,mul_le_of_le_one_left hr.le ht.2⟩

lemma pull (hr : 0<r) (hs : s∈Icc 0 r) (hg : ContinuousOn g (Icc s r))
    (h₀ : ∀ t∈Ioc 0 (s/r),f t=0)
    (h : ∀ t∈Ioc (s/r) 1,f t=r*g (r*t)) :
    Integrable f timeMeasure ∧ (∫ t,f t ∂timeMeasure)=∫ x in s..r,g x := by
  have hl := div_nonneg hs.1 hr.le
  have hu := (div_le_one hr).mpr hs.2
  have hI : IntegrableOn f (Ioc 0 (s/r)) :=
    (integrableOn_zero (ε':=ℝ)).congr_fun (fun _ ht => (h₀ _ ht).symm) measurableSet_Ioc
  have hc : ContinuousOn (fun t => r*g (r*t)) (Icc (s/r) 1) :=
    continuousOn_const.mul (hg.comp (continuous_const.mul continuous_id').continuousOn
      (fun _ ht => clock_le hr ht))
  have hJ : IntegrableOn f (Ioc (s/r) 1) :=
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun (fun _ ht => (h _ ht).symm)
      measurableSet_Ioc
  constructor
  · change IntegrableOn f (Ioc 0 1)
    rw [← Ioc_union_Ioc_eq_Ioc hl hu]
    exact hI.union hJ
  unfold timeMeasure
  rw [← Ioc_union_Ioc_eq_Ioc hl hu,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc hI hJ,setIntegral_eq_zero_of_forall_eq_zero h₀,zero_add,
    setIntegral_congr_fun measurableSet_Ioc (show EqOn f (fun t => r*g (r*t)) (Ioc (s/r) 1) from h),
    ← intervalIntegral.integral_of_le hu,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left g hr.ne',mul_div_cancel₀ _ hr.ne',mul_one,
    smul_eq_mul,mul_inv_cancel_left₀ hr.ne']

end PL01.Family.TwoQuery.Pattern
