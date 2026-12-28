import PL01.JetBound
/-! Gradient descent has finite length, even with no separate assumption
that the lower bound in the PL inequality is attained. -/
open Set Filter Real
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {o x : E} {p h : ℝ}

def envelopeRatio (p h : ℝ) := √(1-p*h*(2-h))
def reach (p h : ℝ) := 2*(h/(1-envelopeRatio p h))^2

lemma envelope_lt (hp : 0 < p) (hh : 0 < h) (hh' : h < 2) : envelopeRatio p h < 1 := by
  unfold envelopeRatio
  rw [Real.sqrt_lt' zero_lt_one]
  have ht := mul_pos (mul_pos hp hh) (sub_pos.mpr hh')
  linarith only [ht]

lemma geometric_steps (hp : 0 < p) (hp' : p < 1) (hh : 0 < h) (hh' : h < 2)
    (pl : PL F p) (hn : ∀ u, 0 ≤ F.f u) (x : E) (n : ℕ) :
    dist ((step F h)^[n] x) ((step F h)^[n+1] x) ≤ h*√(2*F.f x)*envelopeRatio p h^n := by
  have hh2 := sub_pos.mpr hh'
  have hr : 0 ≤ 1-p*h*(2-h) := by
    have h0 : h*(2-h) ≤ 1 := by nlinarith [sq_nonneg (1-h)]
    linarith only [mul_le_of_le_one_right hp.le h0,hp']
  have hd (z : E) : F.f (step F h z) ≤ (1-p*h*(2-h))*F.f z := by
    linarith only [descent_step F z h,mul_le_mul_of_nonneg_left (pl z) (mul_pos hh hh2).le]
  let y := (step F h)^[n] x
  have h₁ : F.f y ≤ (1-p*h*(2-h))^n*F.f x := iterate_bound hr hd x n
  rw [Function.iterate_succ_apply',dist_eq_norm,step,sub_sub_cancel,norm_smul,
    Real.norm_eq_abs,abs_of_pos hh,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hh.le
  have hx := hn x
  unfold envelopeRatio
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt hr]
  exact (F.descent hn y).trans (by linarith only [h₁])

theorem orbit_limit (hp : 0 < p) (hp' : p < 1) (hh : 0 < h) (hh' : h < 2)
    (pl : PL F p) (hn : ∀ u, 0 ≤ F.f u) (x : E) :
    ∃ o, Tendsto (fun n => (step F h)^[n] x) atTop (𝓝 o) ∧ F.f o=0 ∧
      ∀ n, ‖(step F h)^[n] x-o‖^2 ≤ reach p h*F.f ((step F h)^[n] x) := by
  have hr := envelope_lt hp hh hh'
  have hd := geometric_steps hp hp' hh hh' pl hn
  obtain ⟨o,ho⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr (hd x))
  have ho' (n : ℕ) : Tendsto (fun k => (step F h)^[k] ((step F h)^[n] x)) atTop (𝓝 o) := by
    simp_rw [← Function.iterate_add_apply]
    exact ho.comp (tendsto_add_atTop_nat n)
  refine ⟨o,ho,?_,?_⟩
  · have hc : Continuous (step F h) := continuous_id.sub (F.cont.const_smul _)
    have h₁ : Tendsto (fun n => (step F h)^[n+1] x) atTop (𝓝 (step F h o)) := by
      simp_rw [Function.iterate_succ_apply']
      exact (hc.tendsto o).comp ho
    have he : step F h o=o := tendsto_nhds_unique h₁ (ho.comp (tendsto_add_atTop_nat 1))
    have hg : F.g o=0 := by
      rw [step,sub_eq_self] at he
      exact (smul_eq_zero.mp he).resolve_left hh.ne'
    have h₂ := pl o
    rw [hg,norm_zero] at h₂
    nlinarith only [h₂,hp,hn o]
  · intro n
    let y := (step F h)^[n] x
    have hv := dist_le_of_le_geometric_of_tendsto₀ _ _ hr (hd y) (ho' n)
    rw [Function.iterate_zero_apply,dist_eq_norm] at hv
    refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans ?_
    unfold reach
    rw [div_pow,mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) (hn y)),div_pow]
    unfold y
    exact le_of_eq (by ring)

#print axioms orbit_limit
end PL01
