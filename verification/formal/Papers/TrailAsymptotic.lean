import Papers.TrailGaps
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Trails

open Asymptotics Seeds
open scoped Topology
def series (C p : ℝ) := 1-2*W a₀^2*p+C*p^(5/3:ℝ)
def Accurate (F : ℝ → ℝ) (C : ℝ) : Prop :=
  (fun p => F p-series C p) =O[𝓝[>] (0:ℝ)] (fun p => p^2)
def curve (f : ℝ → ℝ) (p : ℝ) := benchmark a₀ (eta p) (f (eta p))
def adjust (f : ℝ → ℝ) (x : ℝ) :=
  f x-2*W a₀^2*x/(1+x^3)-f 0/(1+x^3)^(5/3:ℝ)

lemma adjust_eq {p η : ℝ} (h : Band p η) (f : ℝ → ℝ) :
    benchmark a₀ η (f η)-series (f 0) p=η^5*adjust f η := by
  have he := h.pos
  have hn : p^(5/3:ℝ)=η^5/(1+η^3)^(5/3:ℝ) := by
    rw [h.rep,Real.div_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul he.le]
    norm_num
  rw [benchmark,series,hn,adjust,h.rep]
  have ht : 1+η^3 ≠ 0 := by positivity
  field_simp
  ring

lemma eta_small : Tendsto eta (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : ContinuousAt (fun p : ℝ => p/(1-p)) 0 := by fun_prop (disch:=norm_num)
  have hh := (Real.continuousAt_rpow_const (0/(1-0)) (1/3) (Or.inr (by norm_num))).tendsto.comp
    h.tendsto
  have hv : Tendsto eta (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def,zero_div,Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)] using! hh
  exact hv.mono_left nhdsWithin_le_nhds

lemma bands : ∀ᶠ p in 𝓝[>] (0:ℝ), Band p (eta p) := by
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds
    (by norm_num : (0:ℝ)<1/216000000001)).filter_mono nhdsWithin_le_nhds]
    with p h hp using band (mem_Ioi.mp h) hp.le

lemma series_bound {f : ℝ → ℝ} (h : DifferentiableAt ℝ f 0) :
    Accurate (curve f) (f 0) := by
  have ha : DifferentiableAt ℝ (adjust f) 0 := by
    unfold adjust
    fun_prop (disch:=norm_num)
  have hv : adjust f 0=0 := by simp [adjust]
  obtain ⟨k,hk,ht⟩ := ha.isBigO_sub.exists_pos
  apply isBigO_iff.mpr
  refine ⟨4*k,?_⟩
  filter_upwards [bands,eta_small.eventually ht.bound] with p hp he
  have hx := hp.pos
  simp only [hv,sub_zero,Real.norm_eq_abs,abs_of_pos hx] at he
  rw [curve,adjust_eq hp,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hx.le 5),
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg p)]
  have hl : eta p^3 ≤ 2*p := by
    have hj := hp.small
    have hw : eta p^3 ≤ 1 := by linarith only [pow_le_pow_left₀ hx.le hj 3]
    have hh : p*(1+eta p^3)=eta p^3 := (eq_div_iff (by positivity)).mp hp.rep
    linarith only [hh,mul_le_mul_of_nonneg_left hw hp.hp.le]
  linarith only [mul_le_mul_of_nonneg_left he (pow_nonneg hx.le 5),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hx.le 3) hl 2) hk.le]

end PL01.Family.Coin.Trails
