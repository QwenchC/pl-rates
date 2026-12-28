import Papers.ElderNorming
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
def scalar (X : ℝ → E) (w : E) (t : ℝ) := ⟪w,X t⟫
def cap (X : ℝ → E) (w : ℕ → E) (t : ℝ) := ⨆ i, |deriv (scalar X (w i)) t|
def reach (X : ℝ → E) (w : ℕ → E) (t : ℝ) := ∫ u in (0:ℝ)..t, cap X w u

lemma inner_ae : ∀ᵐ t ∂timeMeasure,t∈Ioo (0:ℝ) 1 := by
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  have h₁ : ∀ᵐ t : ℝ, t≠1 := by simp [ae_iff]
  filter_upwards [h₁] with t ht h using ⟨h.1,h.2.lt_of_ne ht⟩

omit [CompleteSpace E] in
lemma deriv_le (H : Speed R X) (ht : t∈Ioo (0:ℝ) 1) : ‖deriv X t‖≤R := by
  apply norm_deriv_le_of_lip' H.1
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with y hy
  rw [Real.norm_eq_abs,mul_comm]
  exact H.2 y hy t (Ioo_subset_Icc_self ht)

variable {w : ℕ → E} (H : Speed R X) (K : Norming X w)
include H K
omit [CompleteSpace E] in
lemma scalar_speed (i : ℕ) : Speed R (scalar X (w i)) := by
  refine ⟨H.1,?_⟩
  intro u hu v hv
  rw [scalar,scalar,← inner_sub_right,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (K.unit i)).trans (H.2 u hu v hv))

omit [CompleteSpace E] in
lemma scalar_ac (i : ℕ) : AbsolutelyContinuousOnInterval (scalar X (w i)) 0 1 := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K:=⟨R,H.1⟩)
  rw [uIcc_of_le zero_le_one]
  exact (H.scalar_speed K i).lip

omit [CompleteSpace E] in
lemma bound (ht : t∈Ioo (0:ℝ) 1) (i : ℕ) : |deriv (scalar X (w i)) t|≤R := by
  rw [← Real.norm_eq_abs]
  exact (H.scalar_speed K i).deriv_le ht

omit [CompleteSpace E] in
lemma below (ht : t∈Ioo (0:ℝ) 1) (i : ℕ) : |deriv (scalar X (w i)) t|≤cap X w t :=
  le_ciSup (show BddAbove (range fun j => |deriv (scalar X (w j)) t|) from
    ⟨R,forall_mem_range.mpr (H.bound K ht)⟩) i

omit [CompleteSpace E] in
lemma integral : IntervalIntegrable (cap X w) volume 0 1 := by
  have hm : Measurable (cap X w) := Measurable.iSup fun i => (measurable_deriv _).abs
  apply (intervalIntegrable_const (c:=R)).mono_fun hm.aestronglyMeasurable
  rw [uIoc_of_le zero_le_one]
  filter_upwards [inner_ae] with t ht
  have hn := (abs_nonneg _).trans (H.below K ht 0)
  rw [Real.norm_eq_abs,abs_of_nonneg hn,Real.norm_eq_abs,abs_of_nonneg H.1]
  exact ciSup_le (H.bound K ht)
end Speed

end PL01.Family.TwoQuery.Dual
