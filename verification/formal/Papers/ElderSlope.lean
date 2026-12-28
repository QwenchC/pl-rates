import Papers.ElderDistance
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

lemma sharp_coordinate {b : ℕ → ℝ} {ρ : ℝ} (h : 0<ρ) :
    ∃ i,(⨆ j,|b j|)^2-b i^2<ρ^2 := by
  let M := ⨆ j,|b j|
  by_contra! e
  have hs (i : ℕ) : b i^2≤M^2-ρ^2 := by unfold M;linarith only [e i]
  have hn := (sq_nonneg _).trans (hs 0)
  have hu : M≤√(M^2-ρ^2) := by
    apply ciSup_le
    intro i
    exact Real.abs_le_sqrt (hs i)
  have hl : 0≤M := by
    have hb : BddAbove (range (fun j => |b j|)) :=
      ⟨√(M^2-ρ^2),forall_mem_range.mpr fun i => Real.abs_le_sqrt (hs i)⟩
    exact (abs_nonneg (b 0)).trans (le_ciSup hb 0)
  have he := pow_le_pow_left₀ hl hu 2
  rw [Real.sq_sqrt hn] at he
  linarith [sq_pos_of_pos h]

omit [CompleteSpace E] in
lemma meet {v u : E} {c a : ℝ} (hu : ‖u‖≤1) (h : ‖v‖≤|c|) :
    ‖v-a • u‖^2≤c^2-2*a*⟪u,v⟫+a^2 := by
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_right,real_inner_comm v]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [sq_abs] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hu (n:=2)) (sq_nonneg a)
  linarith only [h₁,h₂]

omit [CompleteSpace E] in
lemma inn (w : E) (X : ℝ → E) (t y : ℝ) :
    ⟪w,slope X t y⟫=slope (scalar X w) t y := by
  rw [slope_def_module,slope_def_module,real_inner_smul_right,inner_sub_right]
  rfl

variable {w : ℕ → E}
omit [CompleteSpace E] in
lemma near (H : Speed R X) (K : Norming X w) (ht : t∈Ioo (0:ℝ) 1)
    (hr : HasDerivAt (reach X w) (cap X w t) t)
    (hd : ∀ i,DifferentiableAt ℝ (scalar X (w i)) t)
    {ρ : ℝ} (hρ : 0<ρ) :
    ∃ v : E,∀ᶠ y in 𝓝[≠] t,dist (slope X t y) v<ρ := by
  let b := fun i => deriv (scalar X (w i)) t
  obtain ⟨i,hi⟩ := sharp_coordinate (b:=b) hρ
  refine ⟨b i • w i,?_⟩
  have ht₁ := hasDerivAt_iff_tendsto_slope.mp hr
  have ht₂ := hasDerivAt_iff_tendsto_slope.mp (hd i).hasDerivAt
  have hc : Tendsto (fun y => slope (reach X w) t y^2-
      2*b i*slope (scalar X (w i)) t y+b i^2) (𝓝[≠] t) (𝓝 (cap X w t^2-2*b i*b i+b i^2)) :=
    ((ht₁.pow 2).sub (ht₂.const_mul _)).add_const _
  have hp : cap X w t^2-2*b i*b i+b i^2<ρ^2 := by
    change cap X w t^2-b i^2<ρ^2 at hi
    linarith
  filter_upwards [hc.eventually (gt_mem_nhds hp),H.slope_le K ht] with y h₁ h₂
  rw [dist_eq_norm]
  have hb := meet (a:=b i) (K.unit i) h₂
  rw [inn] at hb
  exact lt_of_pow_lt_pow_left₀ 2 hρ.le (hb.trans_lt h₁)
end Speed

end PL01.Family.TwoQuery.Dual
