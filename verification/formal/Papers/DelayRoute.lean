import Papers.DelayStart
/-! Every point of the delayed path is visited by the original no later. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
namespace Delay
open PL01.Family.Interp.Billiard.Trace (Along)
omit [Fintype ι]

lemma in_time (h : P.Route X 0) (ht : t ∈ Icc (0:ℝ) P.T) :
    start P.x (X t) t ∈ Icc (0:ℝ) t := by
  have hl := h.2.2.1 _ P.beginAt _ ht
  rw [sub_zero,abs_of_nonneg ht.1,h.1] at hl
  exact ⟨sub_nonneg.mpr hl,sub_le_self _ (norm_nonneg _)⟩

lemma earlier (h : P.Route X 0) (ht : t ∈ Icc (0:ℝ) P.T)
    (he : ∀ q ∈ Icc (0:ℝ) t, Along P.x (X q) (X t)) (hr : r ∈ Icc (0:ℝ) P.T) :
    ∃ q ∈ Icc (0:ℝ) r, delay P X t r=X q := by
  rcases le_total t r with e|e
  · exact ⟨r,right_mem_Icc.mpr hr.1,rest e⟩
  let g := fun q => ‖X q-P.x‖
  have hc : ContinuousOn g (Icc 0 r) := ((h.oneLip.continuousOn.mono
    (Icc_subset_Icc le_rfl hr.2)).sub continuousOn_const).norm
  have ha := h.2.2.1 _ hr _ ht
  rw [abs_of_nonneg (sub_nonneg.mpr e)] at ha
  have hb := he r ⟨hr.1,e⟩
  unfold Along at hb
  have hv : max 0 (r-start P.x (X t) t) ∈ Icc (g 0) (g r) := by
    refine ⟨by simpa only [g,h.1,sub_self,norm_zero] using le_max_left 0 (r-start P.x (X t) t),
      max_le (norm_nonneg _) ?_⟩
    unfold g start;linarith
  obtain ⟨q,hq,hq'⟩ := intermediate_value_Icc hr.1 hc hv
  refine ⟨q,hq,?_⟩
  rw [delay,ite_eq_left e,launch,← hq']
  exact project (he _ ⟨hq.1,hq.2.trans e⟩)

lemma valid (h : P.Route X 0) (ht : t ∈ Icc (0:ℝ) P.T)
    (he : ∀ q ∈ Icc (0:ℝ) t, Along P.x (X q) (X t)) : P.Route (delay P X t) 0 := by
  refine ⟨waits (in_time h ht).1,(rest ht.2).trans h.2.1,?_,?_⟩
  · intro u hu v hv
    rcases le_total u v with e|e
    · rw [abs_of_nonneg (sub_nonneg.mpr e)]
      exact launch_lip h ht hu hv e
    rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr e)]
    exact launch_lip h ht hv hu e
  intro i r hr
  obtain ⟨q,hq,hq'⟩ := earlier h ht he hr
  rw [hq']
  apply le_trans _ (h.2.2.2 i q ⟨hq.1,hq.2.trans hr.2⟩)
  unfold Arena.slack
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.1 hq.2 2) (P.hl.trans P.ha.le))
    (by norm_num)) _

lemma line (hle : start P.x (X t) t < t) :
    StepLine (delay P X t) (start P.x (X t) t) t := by
  have hn : X t-P.x ≠ 0 := by
    intro he
    simp [start,he] at hle
  refine ⟨_,dir_norm hn,?_⟩
  intro s hs
  rw [waits le_rfl,delay,ite_eq_left hs.2,launch,max_eq_right (sub_nonneg.mpr hs.1),add_sub_cancel_left]

end Delay

end PL01.Family.Interp.Billiard
