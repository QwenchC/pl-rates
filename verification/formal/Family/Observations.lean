import Family.Closed
/-! Compactness for finite or countable sets of fixed gradient expressions. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Ultra
universe u
open UniformSpace

variable {p ℓ : ℝ}

theorem compact_range {W : Type*} [TopologicalSpace W] [TopologicalSpace.PseudoMetrizableSpace W]
    (U : Model.{u} p ℓ → W)
    (h : ∀ A : ℕ → Model.{u} p ℓ, Tendsto (fun i => U (A i)) along (𝓝 (U (limit A)))) :
    IsCompact (Set.range U) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro v hv
  choose A hA using hv
  have hh : MapClusterPt (U (limit A)) atTop v := by
    apply mapClusterPt_iff_ultrafilter.mpr
    exact ⟨ultr,along_le,(h A).congr' (Eventually.of_forall hA)⟩
  exact ⟨_,mem_range_self _,hh.tendsto_subseq⟩

theorem compact_observations {ι : Type*} [Countable ι] (p ℓ : ℝ) (v w : ι → Point) :
    IsCompact (Set.range (fun D : Model.{u} p ℓ =>
      fun i => ((v i).val D,(v i).innerVal (w i) D))) := by
  apply compact_range
  intro A
  exact tendsto_pi_nhds.mpr (fun i => ((v i).val_tendsto A).prodMk_nhds
    ((v i).inner_tendsto (w i) A))

namespace Point
def worst (p ℓ : ℝ) (v : Point) := sSup (Set.range (fun D : Model.{u} p ℓ => v.val D))

lemma attain (v : Point) (h : Nonempty (Model.{u} p ℓ)) :
    IsGreatest (Set.range (fun D : Model.{u} p ℓ => v.val D)) (worst.{u} p ℓ v) := by
  have hc := compact_range (fun D : Model.{u} p ℓ => v.val D) v.val_tendsto
  exact ⟨hc.sSup_mem (range_nonempty _), fun _ ht => le_csSup hc.bddAbove ht⟩

lemma bounded (v : Point) (D : Model.{u} p ℓ) :
    v.val D ≤ worst.{u} p ℓ v := (v.attain ⟨D⟩).2 (mem_range_self _)

lemma norm_bound (p ℓ : ℝ) (v : Point) :
    ∃ C > 0, ∀ D : Model.{u} p ℓ, ‖v.run D‖^2/2 ≤ C := by
  have hc := compact_range (fun D : Model.{u} p ℓ => v.innerVal v D) (v.inner_tendsto v)
  obtain ⟨C,hC⟩ := hc.bddAbove
  refine ⟨1+|C|,by positivity,?_⟩
  intro D
  have hh : ⟪v.run D,v.run D⟫ ≤ C := hC (mem_range_self _)
  rw [real_inner_self_eq_norm_sq] at hh
  linarith only [hh,le_abs_self C,abs_nonneg C]

def slope (v w : Point) (D : Model.{u} p ℓ) := v.grad.innerVal w D

lemma slope_bound (p ℓ : ℝ) (v w : Point) (d : ℝ) :
    ∃ C > 0, ∀ D : Model.{u} p ℓ, |v.slope w D-d| ≤ C := by
  have hc := compact_range (fun D : Model.{u} p ℓ => |v.slope w D-d|)
    (fun A => ((v.grad.inner_tendsto w A).sub_const d).abs)
  obtain ⟨C,hC⟩ := hc.bddAbove
  exact ⟨1+|C|,by positivity,fun D => (hC (mem_range_self D)).trans
    ((le_abs_self C).trans (le_add_of_nonneg_left zero_le_one))⟩

def Common (p ℓ : ℝ) (v w : Point) (d : ℝ) : Prop :=
  ∀ D : Model.{u} p ℓ, v.val D=worst.{u} p ℓ v → v.slope w D=d

lemma uniform_slope {v w : Point} {d ε : ℝ} (h : Common.{u} p ℓ v w d) (he : 0 < ε) :
    ∃ δ > 0, ∀ D : Model.{u} p ℓ, worst.{u} p ℓ v - δ < v.val D → |v.slope w D-d| ≤ ε := by
  by_contra! hn
  choose A ht hs using fun i : ℕ => hn (1/((i:ℝ)+1)) (by positivity)
  have hl : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) along (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left along_le
  have hh : worst.{u} p ℓ v-0 ≤ v.val (limit A) :=
    le_of_tendsto_of_tendsto (hl.const_sub _) (v.val_tendsto A)
      (Eventually.of_forall (fun i => (ht i).le))
  rw [sub_zero] at hh
  have h0 := h (limit A) (le_antisymm (v.bounded _) hh)
  have h1 : ε ≤ |v.slope w (limit A)-d| :=
    ge_of_tendsto (((v.grad.inner_tendsto w A).sub_const d).abs)
      (Eventually.of_forall (fun i => (hs i).le))
  rw [h0,sub_self,abs_zero] at h1
  exact he.not_ge h1

def shift (v w : Point) (t : ℝ) := v.add (w.smul t)

lemma variation (v w : Point) (t : ℝ) (D : Model.{u} p ℓ) :
    |(v.shift w t).val D-v.val D-t*v.slope w D| ≤ t^2*(‖w.run D‖^2/2) := by
  have h := D.F.quadratic (v.run D) (t • w.run D)
  rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_div_assoc] at h
  exact h

lemma worst_zero (p ℓ : ℝ) (v w : Point) :
    worst.{u} p ℓ (v.shift w 0) = worst.{u} p ℓ v := by
  unfold worst
  have he : (fun D : Model.{u} p ℓ => (v.shift w 0).val D) = fun D => v.val D := by
    funext D
    simp only [val,shift,run,zero_smul,add_zero]
  rw [he]

theorem common_derivative {v w : Point} {d : ℝ} (h : Common.{u} p ℓ v w d)
    (hn : Nonempty (Model.{u} p ℓ)) :
    HasDerivAt (fun t => worst.{u} p ℓ (v.shift w t)) d 0 := by
  obtain ⟨D₀,h₀⟩ := (v.attain hn).1
  change v.val D₀=_ at h₀
  have hd := h D₀ h₀
  obtain ⟨C,hC,hc⟩ := norm_bound.{u} p ℓ w
  obtain ⟨L,hL,hl⟩ := slope_bound.{u} p ℓ v w d
  rw [hasDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε he
  obtain ⟨δ,hδ,hnear⟩ := uniform_slope h (half_pos he)
  rw [Metric.eventually_nhds_iff]
  refine ⟨min ((ε/2)/C) (δ/L),lt_min (by positivity) (by positivity),?_⟩
  intro t ht
  rw [dist_zero_right,Real.norm_eq_abs,lt_min_iff,lt_div_iff₀ hC,lt_div_iff₀ hL] at ht
  simp only [zero_add,worst_zero,Real.norm_eq_abs,smul_eq_mul]
  have ht2 : t^2*C ≤ ε/2*|t| := by
    rw [← sq_abs]
    linarith only [mul_le_mul_of_nonneg_right ht.1.le (abs_nonneg t)]
  have hvar (D : Model.{u} p ℓ) :
      |(v.shift w t).val D-v.val D-t*v.slope w D| ≤ ε/2*|t| :=
    (variation _ _ _ _).trans ((mul_le_mul_of_nonneg_left (hc D) (sq_nonneg _)).trans ht2)
  apply abs_le.mpr
  constructor
  · have hy := (abs_le.mp (hvar D₀)).1
    rw [h₀,hd] at hy
    linarith only [hy,(v.shift w t).bounded D₀,mul_nonneg he.le (abs_nonneg t)]
  obtain ⟨D,hx⟩ := ((v.shift w t).attain hn).1
  have hy := (abs_le.mp (hvar D)).2
  have hh := (le_abs_self (t*(v.slope w D-d)))
  rw [abs_mul] at hh
  rw [← hx]
  rcases lt_or_ge (worst.{u} p ℓ v-δ) (v.val D) with hv|hv
  · linarith only [hy,v.bounded D,hh,mul_le_mul_of_nonneg_left (hnear D hv) (abs_nonneg t)]
  linarith only [hy,hv,ht.2,hh,mul_le_mul_of_nonneg_left (hl D) (abs_nonneg t),
    mul_nonneg he.le (abs_nonneg t)]

#print axioms common_derivative
end Point
end PL01.Family.Ultra
