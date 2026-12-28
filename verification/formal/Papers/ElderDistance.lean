import Papers.ElderSpeed
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Dual
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open MeasureTheory Metric Interp
open scoped RealInnerProductSpace Interval
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {R a t x y : ℝ} {X : ℝ → E} {d : Data E} {P T : Law a}

namespace Speed

lemma nested (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (h : x≤y) :
    uIcc x y ⊆ uIcc (0:ℝ) 1 := by
  rw [uIcc_of_le h,uIcc_of_le zero_le_one]
  exact Icc_subset_Icc hx.1 hy.2

variable {w : ℕ → E} (H : Speed R X) (K : Norming X w)
include H K
omit [CompleteSpace E] in
lemma chord_le (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (h : x≤y) :
    ‖X y-X x‖≤|reach X w y-reach X w x| := by
  have hn := nested hx hy h
  have h₀ (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :=
    (H.integral K).mono_set (nested (left_mem_Icc.mpr zero_le_one) hu hu.1)
  apply K.bound x hx y hy _ (abs_nonneg _)
  intro i
  have hs := (H.scalar_ac K i).mono hn
  rw [reach,reach,intervalIntegral.integral_interval_sub_left (h₀ y hy) (h₀ x hx)]
  rw [inner_sub_right]
  change |scalar X (w i) y-scalar X (w i) x|≤_
  rw [← hs.integral_deriv_eq_sub]
  exact (intervalIntegral.abs_integral_le_integral_abs h).trans
    ((intervalIntegral.integral_mono_on_of_le_Ioo h hs.intervalIntegrable_deriv.abs
       ((H.integral K).mono_set hn) (fun u hu => H.below K
        ⟨hx.1.trans_lt hu.1,hu.2.trans_le hy.2⟩ i)).trans (le_abs_self _))

omit [CompleteSpace E] in
lemma slope_le (ht : t∈Ioo (0:ℝ) 1) :
    ∀ᶠ y in 𝓝[≠] t, ‖slope X t y‖≤|slope (reach X w) t y| := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] with y hy
  have hx := Ioo_subset_Icc_self ht
  have he : ‖X y-X t‖≤|reach X w y-reach X w t| := by
    rcases le_total t y with hl|hl
    · exact H.chord_le K hx hy hl
    rw [norm_sub_rev,abs_sub_comm]
    exact H.chord_le K hy hx hl
  rw [slope_def_module,slope_def_module,norm_smul,Real.norm_eq_abs,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
end Speed

end PL01.Family.TwoQuery.Dual
