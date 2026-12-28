import Papers.NerineGrid
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Oracle
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n i : ℕ} {q : Plan}

open MeasureTheory

lemma cell_bound {f : ℝ → ℝ} (hf : Continuous f) {δ ε : ℝ}
    (hu : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, dist x y < δ → dist (f x) (f y) < ε)
    (hd : 1/(n:ℝ) < δ) (hi : i < n) :
    ‖(∫ x in edge n i..edge n (i+1), f x)-(n:ℝ)⁻¹*f (center n i)‖ ≤ ε/n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi
  have he : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  have ha : 0 ≤ edge n i := by unfold edge; positivity
  have hb : edge n (i+1) ≤ 1 := by
    simp only [edge,Nat.cast_add,Nat.cast_one]
    rw [div_le_iff₀ hn]
    simpa using he
  have hl : edge n i ≤ center n i := by
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  have hr : center n i ≤ edge n (i+1) := by
    simp only [edge,center,Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  have len : edge n (i+1)-edge n i=1/n := by
    simp only [edge,Nat.cast_add,Nat.cast_one]
    ring
  let c := f (center n i)
  have h : ∀ x ∈ Set.uIoc (edge n i) (edge n (i+1)), ‖f x-c‖ ≤ ε := by
    intro x hx
    rw [uIoc_of_le (hl.trans hr)] at hx
    have hm := hu x ⟨ha.trans hx.1.le,hx.2.trans hb⟩ _ (center_mem hi)
      (show dist x (center n i) < δ by
        rw [Real.dist_eq,abs_lt]
        constructor <;> linarith only [hl,hr,hx.1,hx.2,hd,len])
    simpa only [dist_eq_norm] using hm.le
  have ht := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,len,smul_eq_mul,abs_of_nonneg (by positivity),one_div] at ht
  simpa only [c,div_eq_mul_inv] using ht

theorem convergence {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => avg n (fun i => f (center n i))) atTop
      (𝓝 (∫ x in (0:ℝ)..1, f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s:=Icc (0:ℝ) 1) hf.continuousOn)
    (ε/2) (by positivity)
  have ht := tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds hδ),eventually_gt_atTop (0:ℕ)] with n hd hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he := intervalIntegral.sum_integral_adjacent_intervals
      (f:=f) (μ:=volume) (a:=edge n) (n:=n) (fun _ _ => hf.intervalIntegrable _ _)
  rw [show edge n 0=0 by simp [edge],show edge n n=1 from div_self hp.ne'] at he
  rw [dist_comm,dist_eq_norm,←he,avg,smul_eq_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans (Finset.sum_le_sum
    fun i hi => cell_bound hf hu hd (Finset.mem_range.mp hi))) ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp
  linarith only [hε]

end PL01.Family.Coin.Seeds.Interval
