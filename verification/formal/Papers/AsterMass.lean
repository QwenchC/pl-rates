import Papers.AsterLimits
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

lemma total : M.make.total=u := by
  rw [Weight.total,measureReal_def,make]
  exact (congrArg ENNReal.toReal M.mass).trans (ENNReal.toReal_ofReal M.positive)
lemma empty (hx : x≤ s) : M.make.density x=0 := by
  change (M.cdf.measure (Iio x)).toReal=0
  rw [M.cdf.measure_Iio M.bot,M.left_zero hx]
  simp
lemma value (hx : x∈Ioc s 1) : M.make.density x=f x := by
  change (M.cdf.measure (Iio x)).toReal=_
  rw [M.cdf.measure_Iio M.bot,M.left_at hx,sub_zero,ENNReal.toReal_ofReal
    (M.above ⟨hx.1.le,hx.2⟩)]
lemma jump (hs : s<1) : M.make.μ.real {s}=f s := by
  change (M.cdf.measure {s}).toReal=_
  have eq : M.cdf s=f s := cum_middle ⟨le_rfl,hs⟩ _ _
  rw [M.cdf.measure_singleton,M.left_zero le_rfl,eq,sub_zero,ENNReal.toReal_ofReal M.lo]
lemma extra (hs : s<1) : M.make.μ.real {1}=u-f 1 := by
  change (M.cdf.measure {1}).toReal=_
  have eq : M.cdf 1=u := M.after le_rfl
  rw [M.cdf.measure_singleton,M.left_at ⟨hs,le_rfl⟩,eq,
    ENNReal.toReal_ofReal (sub_nonneg.mpr M.hi)]
lemma point (hs : s=1) : M.make.μ.real {1}=u := by
  change (M.cdf.measure {1}).toReal=_
  have eq : M.cdf 1=u := M.after le_rfl
  rw [M.cdf.measure_singleton,M.left_zero hs.ge,eq,sub_zero,ENNReal.toReal_ofReal M.positive]

lemma stop (hx : x∈Icc s 1) (he : f x=u) : ∀ᵐ t ∂M.make.μ,t∈Icc s x := by
  apply M.ae_ge.and
  apply M.ae_le
  rcases hx.2.eq_or_lt with h|h
  · exact M.after h.ge
  exact (cum_middle ⟨hx.1,h⟩ u f).trans he
lemma support : M.make.μ.support ⊆ Icc s 1 :=
  Measure.support_subset_of_isClosed isClosed_Icc M.bounded

lemma interior (hx : x∈Ioo s 1) (h : ∀ᶠ y in 𝓝[>] x,f x<f y) :
    x∈M.make.μ.support := by
  rw [Measure.mem_support_iff_forall]
  intro S hS
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hS
  obtain ⟨y,hy,hb,hl⟩ := (h.and (eventually_mem_set.mpr
    (Ioo_mem_nhdsGT hab.2) |>.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hx.2)))).exists
  apply lt_of_lt_of_le _ (measure_mono (show Ioc x y⊆S from
    fun t ht => hs ⟨hab.1.trans ht.1,ht.2.trans_lt hb.2⟩))
  change 0<M.cdf.measure (Ioc x y)
  rw [M.cdf.measure_Ioc,ENNReal.ofReal_pos]
  have h₀ : M.cdf x=f x := cum_middle ⟨hx.1.le,hx.2⟩ _ _
  have h₁ : M.cdf y=f y := cum_middle ⟨hx.1.le.trans hl.1.le,hl.2⟩ _ _
  rwa [h₀,h₁,sub_pos]
end Ramp

end PL01.Family.TwoQuery.Pattern
