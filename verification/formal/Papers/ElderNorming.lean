import Papers.ErrorEnergy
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
/-- A countable collection of scalar tests that determines all chord lengths.
    The ambient real Hilbert space need not be separable. -/
structure Norming (X : ℝ → E) (w : ℕ → E) : Prop where
  unit : ∀ n, ‖w n‖≤1
  bound : ∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,∀ c : ℝ,0≤c →
    (∀ n, |⟪w n,X y-X x⟫|≤c) → ‖X y-X x‖≤c

def unit (v : E) : E := ‖v‖⁻¹ • v

omit [CompleteSpace E] in
lemma unscale (v : E) : ‖v‖ • unit v=v := by
  by_cases h : v=0
  · simp [h,unit]
  rw [unit,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]
omit [CompleteSpace E] in
lemma unit_bound (v : E) : ‖unit v‖≤1 := by
  by_cases h : v=0
  · simp [h,unit]
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma lip (H : Speed R X) : LipschitzOnWith ⟨R,H.1⟩ X (Icc (0:ℝ) 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [dist_eq_norm,Real.dist_eq,mul_comm]
  exact H.2 u hu v hv

abbrev Pair := ↥(Icc (0:ℝ) 1) × ↥(Icc (0:ℝ) 1)

omit [CompleteSpace E] in
lemma norming (H : Speed R X) : ∃ w : ℕ → E, Norming X w := by
  let _ : Nonempty ↥(Icc (0:ℝ) 1) := ⟨⟨0,left_mem_Icc.mpr zero_le_one⟩⟩
  let F := fun p : Pair => X p.2-X p.1
  have hc : Continuous F :=
    (H.lip.continuousOn.domRestrict.comp continuous_snd).sub
      (H.lip.continuousOn.domRestrict.comp continuous_fst)
  let q := TopologicalSpace.denseSeq Pair
  have hd : DenseRange q := TopologicalSpace.denseRange_denseSeq Pair
  refine ⟨fun n => unit (F (q n)),fun n => unit_bound _,?_⟩
  intro x hx y hy c hc₀ ht
  have hh (p : Pair) : |⟪F p,X y-X x⟫|≤‖F p‖*c := by
    refine hd.induction_on (p:=fun u => |⟪F u,X y-X x⟫|≤‖F u‖*c) p
      (isClosed_le (hc.inner continuous_const).abs (hc.norm.mul continuous_const)) ?_
    intro n
    have ha := mul_le_mul_of_nonneg_left (ht n) (norm_nonneg (F (q n)))
    rwa [← abs_of_nonneg (norm_nonneg (F (q n))),← abs_mul,← real_inner_smul_left,
      abs_of_nonneg (norm_nonneg _),unscale] at ha
  have hm : |⟪X y-X x,X y-X x⟫|≤‖X y-X x‖*c := hh (⟨x,hx⟩,⟨y,hy⟩)
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at hm
  nlinarith
end Speed

end PL01.Family.TwoQuery.Dual
