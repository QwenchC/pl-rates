import Family.OMinimax
/-! Sharp leading constant with explicit bounds uniform in the number of queries. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

open Module intervalIntegral Interp.PairTest

variable {ε r z : ℝ} {n : ℕ}

lemma circle_integral : (∫ t in (0:ℝ)..1, ordinate t)=π/4 := by
  have hh := prim_int 0 1 (le_refl (0:ℝ)) zero_le_one le_rfl
  simp [Interp.PairTest.curve,Interp.PairTest.primitive,ordinate] at hh ⊢
  linarith only [hh]

lemma arc_lower (R : Rate ε 1 r) :
    π/4-proj ε r ≤ (1-2*ε^2)*arcLen ε r := by
  let u := proj ε r
  have hv : 0 ≤ u := R.gt.le.trans (proj_ge ε R.lt.le)
  have hc : Continuous ordinate := by unfold ordinate;fun_prop
  have hi : (∫ x in (0:ℝ)..u, ordinate x) ≤ u := by
    have hh : (∫ x in (0:ℝ)..u, ordinate x) ≤ ∫ _x in (0:ℝ)..u, (1:ℝ) := by
      apply integral_mono_on hv (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      intro x hx
      exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg x]⟩
    simpa using hh
  have he := integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    (hc.intervalIntegrable 0 u) (hc.intervalIntegrable u 1)
  rw [circle_integral] at he
  have hB : bend ε = fun x => ordinate ((1-2*ε^2)*x+2*ε^2) := by
    funext x
    rw [bend,proj,ordinate,show x+2*ε^2*(1-x)=(1-2*ε^2)*x+2*ε^2 by ring]
  rw [arcLen,hB,←smul_eq_mul,smul_integral_comp_mul_add,
    show (1-2*ε^2)*1+2*ε^2=1 by ring,
    show (1-2*ε^2)*r+2*ε^2=u by unfold u proj;ring]
  change π/4-u ≤ _
  linarith only [hi,he]

lemma below_linear (R : Rate ε 1 r) :
    ε/(1+ε)*((π/4-2*ε^2)/(1-2*ε^2)) ≤ r := by
  have he := R.pos
  have hk := sub_pos.mpr R.cap
  rw [div_mul_div_comm,div_le_iff₀ (by positivity)]
  have hi := arc_lower R
  unfold proj at hi
  linarith only [mul_le_mul_of_nonneg_left hi he.le,congrArg (fun x => (1-2*ε^2)*x) R.eq]

lemma rate_lt (R : Rate ε 1 r) : r < ε := by
  have h : arcLen ε r ≤ 1-r := by
    have hh : (∫ x in r..1, bend ε x) ≤ ∫ _x in r..1, (1:ℝ) := by
      apply integral_mono_on R.lt.le ((bend_cont ε).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro x _
      exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg (proj ε x)]⟩
    simpa [arcLen] using hh
  exact R.eq.trans_lt (by rw [mul_one];exact mul_lt_of_lt_one_right R.pos (by linarith only [h,R.gt]))

def root (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (n : ℕ) := minimax E ε n ^ (((2*n:ℕ):ℝ)⁻¹)

variable [FiniteDimensional ℝ E]
theorem roots (R : Rate ε 1 r) (hz : arctan z+z/ε=π/4)
    (hn : 0 < n) (hd : 2*n+2 ≤ finrank ℝ E) :
    r ≤ root E ε n ∧ root E ε n ≤ z := by
  obtain ⟨h1,h2⟩ := between R hz hd
  have hr := pow_nonneg R.gt.le (2*n)
  have he : 0 ≤ (((2*n:ℕ):ℝ)⁻¹) := by positivity
  have hn' : 2*n ≠ 0 := by positivity
  have h3 := Real.rpow_le_rpow hr h1 he
  have h4 := Real.rpow_le_rpow (hr.trans h1) h2 he
  rw [Real.pow_rpow_inv_natCast R.gt.le hn'] at h3
  rw [Real.pow_rpow_inv_natCast (optimal_range R.pos hz).1.le hn'] at h4
  exact ⟨h3,h4⟩

theorem uniform_bounds (he : 0 < ε) (hc : 2*ε^2 < 1) (hn : 0 < n)
    (hd : 2*n+2 ≤ finrank ℝ E) :
    ε/(1+ε)*((π/4-2*ε^2)/(1-2*ε^2)) ≤ root E ε n ∧
    root E ε n ≤ ε/(1+ε)*(π/4+ε^3) := by
  obtain ⟨r,h⟩ := (show Regime ε 1 from ⟨he,hc,one_pos,le_rfl⟩).solution
  obtain ⟨z,hz,_⟩ := optimal_root he
  have hh := roots h hz hn hd
  exact ⟨(below_linear h).trans hh.1,hh.2.trans (above_linear he hz)⟩

theorem cubic {p : ℝ} (hp : 2/3 ≤ p) (hp' : p < 1) (hn : 0 < n)
    (hd : 2*n+2 ≤ finrank ℝ E) :
    |root E ((1-p)/p) n-π/4*(1-p)| ≤ 2*(1-p)^3 := by
  let D := 1-p
  let t := D/p
  have h0 : 0 < p := by linarith
  have hD := sub_pos.mpr hp'
  have h1 : 0 < t := div_pos hD h0
  have h2 : t ≤ 1/2 := (div_le_iff₀ h0).mpr (by unfold D;linarith)
  have h3 : t ≤ 3/2*D :=
    (div_le_iff₀ h0).mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hp) hD.le])
  have h4 : t^2 ≤ 9/4*D^2 := by nlinarith only [pow_le_pow_left₀ h1.le h3 2]
  have h5 : 1/2 ≤ 1-2*t^2 := by nlinarith
  have h6 : 0 < 1-2*t^2 := by linarith only [h5]
  have h7 := uniform_bounds h1 (sub_pos.mp h6) hn hd
  have hd' : t/(1+t)=D := by unfold t D;field_simp;ring
  rw [hd'] at h7
  have h8 : π/4 - (π/4-2*t^2)/(1-2*t^2) ≤ 2*D^2 := by
    rw [sub_le_comm,le_div_iff₀ h6]
    linarith only [mul_le_mul_of_nonneg_left Real.pi_gt_d2.le (sq_nonneg t),
      mul_le_mul_of_nonneg_left h5 (sq_nonneg D),h4,sq_nonneg D]
  have h9 : t^3 ≤ 2*D^2 := by
    linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg t),h4,sq_nonneg D]
  change |root E t n-π/4*D| ≤ 2*D^3
  rw [abs_le]
  have hh : 0 ≤ D := hD.le
  constructor
  · linarith only [h7.1,mul_le_mul_of_nonneg_left h8 hh]
  linarith only [h7.2,mul_le_mul_of_nonneg_left h9 hh]
