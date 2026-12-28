import Papers.AsterSupport
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}
namespace Roll
variable (F : Roll s r U W Ω)
include F

lemma co_cont (ha : 0<a) (i : Fin 3) :
    ContinuousOn ((F.law ha).coefficient i) (Ioc (s/r) 1) := by
  have h : ContinuousOn (fun t => r*(step W Ω i (r*t)/a)) (Icc (s/r) 1) :=
    continuousOn_const.mul (((F.rate i).comp (continuous_const.mul continuous_id').continuousOn
      (fun _ ht => clock_le F.pos ht)).div_const _)
  exact (h.mono Ioc_subset_Icc_self).congr (fun _ ht => F.coefficient_eq ha i ht)

lemma psi_deriv (ha : 0<a) (ht : t∈Ioo (s/r) 1) :
    HasDerivAt (F.law ha).ψ ((-(r/a)) • (fun i => step W Ω i (r*t))) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hc := F.co_cont ha i
  have hi : IntervalIntegrable ((F.law ha).coefficient i) volume t 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.2.le]
    exact hc.mono (fun _ hu => ⟨ht.1.trans_le hu.1,hu.2⟩)
  have hd := intervalIntegral.integral_hasDerivAt_left hi
    ((hc.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hc.continuousAt (Ioc_mem_nhds ht.1 ht.2))
  have he : ((-(r/a)) • (fun i => step W Ω i (r*t))) i= -(F.law ha).coefficient i t := by
    rw [F.coefficient_eq ha i ⟨ht.1,ht.2.le⟩]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  apply hd.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds ht.2] with u hu
  exact (intervalIntegral.integral_of_le (f:=(F.law ha).coefficient i) (μ:=volume)
    (show u≤1 from le_of_lt hu)).symm
lemma step_mem (ha : 0<a) (P : Law a) (d : ℝ) (ht : t∈Ioo (s/r) 1)
    (hh : ((F.law ha).law 1).μ.support∈𝓝 t) :
    (fun i => step W Ω i (r*t))∈Coin.visible P (F.law ha) d (s/r) := by
  have h := F.psi_deriv ha ht
  have hz := Coin.in_span (P:=P) (d:=d) (V:=s/r) (T:=F.law ha)
    (v:=(-(r/a)) • (fun i => step W Ω i (r*t))) ⟨t,inter_mem (Ioo_mem_nhds ht.1 ht.2) hh,h⟩
  have hn := neg_ne_zero.mpr (div_pos F.pos ha).ne'
  simpa only [inv_smul_smul₀ hn] using
    (Coin.visible P (F.law ha) d (s/r)).smul_mem (-(r/a))⁻¹ hz
end Roll

end PL01.Family.TwoQuery.Pattern
