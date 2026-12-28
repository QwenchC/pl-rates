import PL01.Approx
/-! Vary the PL constant from the stronger side, keeping the step fixed. -/
open Set Filter Real
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01
variable {a d h z v s r : ℝ}

lemma angle_param (ha : 0 < a) (z v : ℝ) :
    ContinuousAt (fun x => angle x z v) a := by
  have hK : ContinuousAt K a := by unfold K b A; fun_prop (disch:=positivity)
  have := (Kpos ha).ne'
  unfold angle
  fun_prop
lemma F_param (ha : 0 < a) (z v : ℝ) : ContinuousAt (fun x => F x z v) a :=
  (angle_param ha z v).sub continuousAt_const

lemma root_param (ha : 0 < a) (hz : 0 ≤ z) : ContinuousAt (fun x => root x z) a := by
  apply tendsto_order.mpr
  constructor
  · intro v hv
    rcases le_or_gt v 0 with h|h
    · filter_upwards [lt_mem_nhds ha] with x hx
      exact h.trans_lt (root_pos hx hz)
    · have ht : ∀ᶠ x in 𝓝 a, F x z v < 0 :=
        (F_param ha z v).eventually_lt continuousAt_const (F_left ha hz h hv)
      filter_upwards [lt_mem_nhds ha,ht] with x hx he
      exact lt_root_of_F hx hz he
  · intro v hv
    have ht : ∀ᶠ x in 𝓝 a, 0 < F x z v :=
      continuousAt_const.eventually_lt (F_param ha z v) (F_right ha hz hv)
    filter_upwards [lt_mem_nhds ha,ht] with x hx he
    exact root_lt_of_F hx hz ((root_pos ha hz).trans hv) he

lemma ratio_param (ha : 0 < a) (z : ℝ) {g : ℝ → ℝ} (hg : ContinuousAt g a) :
    ContinuousAt (fun x => ratio x z (g x)) a := by
  have hrad (f : ℝ → ℝ) (hf : ContinuousAt f a) :
      ContinuousAt (fun x => radius x (f x)) a := by
    unfold radius b A
    fun_prop (disch:=positivity)
  exact (hrad _ continuousAt_const).div (hrad _ hg) (radius_pos ha _).ne'

lemma lowK_param (ha : 0 < a) (hv : 0 < v) (hl : v ≤ root a 0) :
    ContinuousAt (fun x => lowK x v) a := by
  simp_rw [lowK_eq _ hv]
  exact ((ratio_param ha 0 continuousAt_const).mul continuousAt_const).div
    (continuous_sin.continuousAt.comp (angle_param ha 0 v)) (low_sin ha hv hl).ne'

lemma lowR_param (ha : 0 < a) (hv : 0 < v) (hl : v ≤ root a 0) :
    ContinuousAt (fun x => lowR x v) a := by
  have hk := lowK_param ha hv hl
  have ht := angle_param ha 0 v
  have hr := ratio_param ha 0 (continuousAt_const (y:=v))
  unfold lowR lowP
  fun_prop (disch:=positivity)

lemma crit_param (ha : 0 < a) (hz : 0 ≤ z) : ContinuousAt (fun x => critical x z) a := by
  have hV := root_param ha hz
  have hr : ContinuousAt (fun x => rho x z) a := ratio_param ha z hV
  unfold critical M
  fun_prop (disch:=positivity)

theorem vary_pattern (ha : 0 < a) (hd : 0 < d) (hd' : d < boundary a) :
    ∃ f g : ℝ → ℝ, ContinuousAt f a ∧ ContinuousAt g a ∧
      f a = d ∧ g a = factor a (1+d) ∧
      ∀ᶠ x in 𝓝 a, Nonempty (Pattern x (f x) (g x)) := by
  rcases lt_or_ge d (critical a 0) with hl|hl
  · let u := lowSolve a d
    have hv : u ∈ Ioc 0 (root a 0) ∧ lowD a u = d := lowSolve_spec ha hd hl.le
    have hu : u < root a 0 := lt_of_le_of_ne hv.1.2 (by
      intro he
      have he' := hv.2
      rw [he,lowD_end ha] at he'
      exact hl.ne he'.symm)
    refine ⟨fun x => lowD x u,fun x => lowR x u,?_,lowR_param ha hv.1.1 hu.le,
      hv.2,(factor_low ha hd hl.le).symm,?_⟩
    · have hk := lowK_param ha hv.1.1 hu.le
      unfold lowD
      fun_prop
    · have hh : ∀ᶠ x in 𝓝 a, u < root x 0 :=
        (root_param ha le_rfl).eventually (lt_mem_nhds hu)
      filter_upwards [lt_mem_nhds ha,hh] with x hx hh'
      exact low_pattern hx hv.1.1 hh'.le
  · obtain ⟨hz,he⟩ := critSolve_spec ha hl hd'
    refine ⟨fun x => critical x (critSolve a d),fun x => rho x (critSolve a d),
      crit_param ha hz,ratio_param ha _ (root_param ha hz),he,?_,?_⟩
    · have hf := factor_crit ha hz
      rwa [he,eq_comm] at hf
    · filter_upwards [lt_mem_nhds ha] with x hx
      exact critical_case hx hz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
lemma descent_step (G : Smooth E) (x : E) (h : ℝ) :
    2*G.f (step G h x) ≤ 2*G.f x - h*(2-h)*‖G.g x‖^2 := by
  have H := upper_quad G x (step G h x)
  have he : G.g x - h • G.g x=(1-h) • G.g x := by rw [sub_smul,one_smul]
  rw [step,sub_sub_sub_cancel_left,he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at H
  unfold step
  linarith only [H]

lemma compare_step (G : Smooth E) (hn : ∀ x, 0 ≤ G.f x) (x : E) (hh : 0 < h)
    (hh' : h < 2) (s : ℝ) :
    G.f (step G s x) ≤ G.f (step G h x)+(2*|h-s|+(h-s)^2)*G.f x := by
  let y := step G h x
  have h1 : ‖G.g y‖^2 ≤ 2*G.f x := by
    refine (G.descent hn y).trans ((descent_step G x h).trans
      (sub_le_self _ (by have := sub_pos.mpr hh'; positivity)))
  have h2 := G.descent hn x
  have hi : ⟪G.g y,G.g x⟫ ≤ 2*G.f x := by
    have ht := sq_nonneg ‖G.g y-G.g x‖
    rw [norm_sub_sq_real] at ht
    linarith only [ht,h1,h2]
  have hi' : -⟪G.g y,G.g x⟫ ≤ 2*G.f x := by
    have ht := sq_nonneg ‖G.g y+G.g x‖
    rw [norm_add_sq_real] at ht
    linarith only [ht,h1,h2]
  have hm : (h-s)*⟪G.g y,G.g x⟫ ≤ |h-s| *(2*G.f x) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨neg_le.mp hi',hi⟩) (abs_nonneg _)
  have H := upper_quad G y (step G s x)
  have he : step G s x-(y-G.g y) = G.g y + (h-s) • G.g x := by
    unfold y step
    rw [sub_smul]
    abel
  rw [he,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at H
  change _ ≤ G.f y+_
  linarith only [H,hm,mul_le_mul_of_nonneg_left h2 (sq_nonneg (h-s))]

lemma exact_comparison {p q r R : ℝ} (hp : p ≤ q) (hh : 0 < h) (hh' : h < 2)
    (A : Exact.{0} p h r) (B : Sharp q s R) : R ≤ r+(2*|h-s|+(h-s)^2) := by
  obtain ⟨G,x,pl,hn,_,hx,he⟩ := B
  have hl : PL G p := fun z => le_trans
    (mul_le_mul_of_nonneg_right (by linarith only [hp] : 2*p ≤ 2*q) (hn z)) (pl z)
  have h0 := A.upper G hl hn x 1
  have h1 := he 1
  rw [Function.iterate_one,pow_one] at h0 h1
  apply le_of_mul_le_mul_right _ hx
  rw [← h1,add_mul]
  exact (compare_step G hn x hh hh' s).trans (add_le_add_left h0 _)

lemma stronger {y : ℝ} (ha : 0 < a) (hy : a < y) : a/(1+a) < y/(1+y) := by
  have := ha.trans hy
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hy]

/-- Right continuity in a throughout the region with curved extremizers,
including the point where the formulas change. -/
theorem factor_sq_right (ha : 0 < a) (hd : 0 < d) (hd' : d < boundary a) :
    Tendsto (fun y => factor y (1+d)^2) (𝓝[>] a) (𝓝 (factor a (1+d)^2)) := by
  obtain ⟨f,g,hf,hg,ef,eg,h⟩ := vary_pattern ha hd hd'
  have h1 : 0 < 1+d := by positivity
  have h2 : 1+d < 2 := by linarith only [hd',boundary_lt ha]
  let J := fun y => g y^2-(2*|1+d-(1+f y)|+(1+d-(1+f y))^2)
  have hj : Tendsto J (𝓝[>] a) (𝓝 (factor a (1+d)^2)) := by
    have t : ContinuousAt J a := by unfold J;fun_prop
    have e : J a = factor a (1+d)^2 := by simp [J,ef,eg]
    rw [← e]
    exact t.continuousWithinAt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hj tendsto_const_nhds ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds h,self_mem_nhdsWithin] with x hx hh
    obtain ⟨C⟩ := hx
    have ht := exact_comparison le_rfl h1 h2 (normalized_rate C.pos h1 h2) C.sharp
    unfold J
    linarith only [ht]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have ht := exact_comparison (stronger ha hx).le h1 h2 (normalized_rate ha h1 h2)
      (normalized_rate.{0} (ha.trans hx) h1 h2).sharp
    simpa using ht

#print axioms factor_sq_right
end PL01
