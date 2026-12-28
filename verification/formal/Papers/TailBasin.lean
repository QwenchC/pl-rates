import Family.Tail
/-! Paper I, §7. A quadratic basin for the whole lower-curvature family. -/
open Set Real Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : Param} {r : ℝ}

namespace Tail
variable (D : Tail E κ r)
variable [FiniteDimensional ℝ E] [CompleteSpace E]

lemma growth (x : E) :
    κ.a/(1+κ.a)/2*‖x-D.endPt‖^2 ≤ D.trace.objective.f x := by
  have ha := D.C.pos
  have hv : ∀ v ∈ D.trace.S, κ.a/2*‖v.1-D.endPt‖^2 ≤ energy κ.m v := by
    rintro _ ⟨v,hv,rfl⟩
    have h := (D.chord D.inV hv D.end_mem (D.nonneg hv)).1
    simp only [sub_zero] at h
    rw [Trace.energy_tag]
    change κ.a/2*‖v.1-D.endPt‖^2 ≤ v.2^2/(2*κ.a)
    apply (le_div_iff₀ (by positivity)).mpr
    have hz := pow_le_pow_left₀ (by positivity) h 2
    rw [norm_sub_rev] at hz
    linarith only [hz]
  let u := D.trace.lift.pt x
  have hu : u ∈ hull D.trace.S := D.trace.lift.mem x
  exact (quadratic_sum ha x u.1 D.endPt).trans
    (add_le_add (Trace.hull_growth (κ:=κ) hv _ hu) le_rfl)

end Tail
namespace Tail
variable (D : Tail E κ r)
def back (s : ℝ) := D.endPt-s • D.T
def linePt (s : ℝ) := (D.back s,κ.a*s)
def shift (x : E) := max 0 (-⟪x-D.endPt,D.T⟫/(1+κ.a))
def center (x : E) := supportSlope κ (D.back (D.shift x)) (x-D.back (D.shift x))

lemma edge_param (s : ℝ) : D.linePt s = D.edge.sample (D.dur-s) := by
  rw [D.sample]
  unfold linePt back endPt
  apply Prod.ext
  · simp only
    module
  · simp only
    linarith only [D.ad]

lemma line_mem {s : ℝ} (hs : s ∈ Icc (0:ℝ) D.dur) : D.linePt s ∈ D.K := by
  right
  rw [D.edge_param]
  exact mem_image_of_mem _ (show D.dur-s ∈ Icc (0:ℝ) D.dur from
    ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩)

lemma score_rel (q : E) (u : E × ℝ) :
    score κ q u - score κ q (D.endPt,0) = u.2^2/(2*κ.a)+κ.m/2*‖u.1-D.endPt‖^2-
      ⟪q-κ.m • D.endPt,u.1-D.endPt⟫ := by
  simp only [score,height,zero_pow (by decide : 2 ≠ 0),zero_div,norm_sub_sq_real,
    inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_self_eq_norm_sq,
    real_inner_comm D.endPt u.1]
  ring

lemma center_eq (x : E) : D.center x-κ.m • D.endPt =
    (x-D.endPt)+(κ.n*D.shift x) • D.T := by
  unfold center supportSlope back Param.n
  module

lemma score_line (x : E) (t : ℝ) :
    score κ (D.center x) (D.linePt t) - score κ (D.center x) (D.endPt,0) =
      κ.A*t^2/2 + t*(⟪x-D.endPt,D.T⟫+κ.n*D.shift x) := by
  have ha := D.C.pos
  rw [D.score_rel,D.center_eq]
  simp only [linePt,back,show D.endPt-t • D.T-D.endPt=-(t • D.T) by abel,norm_neg,norm_smul,
    Real.norm_eq_abs,D.unit,mul_one,sq_abs,inner_neg_right,real_inner_smul_right,
    inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  unfold Param.A Param.n
  field_simp
  ring

lemma shift_nn (x : E) : 0 ≤ D.shift x := le_max_left _ _

lemma opt_shift (x : E) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (t-D.shift x)*(⟪x-D.endPt,D.T⟫+(1+κ.a)*D.shift x) := by
  have ha := D.C.pos
  unfold shift
  rcases le_total (-⟪x-D.endPt,D.T⟫/(1+κ.a)) 0 with hl|hl
  · rw [max_eq_left hl]
    rw [div_le_iff₀ (by positivity),zero_mul] at hl
    rw [sub_zero,mul_zero,add_zero]
    exact mul_nonneg ht (neg_nonpos.mp hl)
  rw [max_eq_right hl,mul_div_cancel₀ _ (by positivity),add_neg_cancel,mul_zero]

lemma line_le (x : E) {t : ℝ} (ht : 0 ≤ t) :
    score κ (D.center x) (D.linePt (D.shift x)) ≤ score κ (D.center x) (D.linePt t) := by
  have h := D.score_line x t
  have h' := D.score_line x (D.shift x)
  have hq := mul_nonneg κ.Apos.le (sq_nonneg (t-D.shift x))
  unfold Param.A at h h' hq
  unfold Param.n at h h'
  linarith only [h,h',D.opt_shift x ht,hq]

def coef := min κ.a κ.A
lemma cpos : 0 < coef (κ:=κ) := lt_min κ.ha κ.Apos
lemma head_ge {x : E} (hx : ‖D.center x-κ.m • D.endPt‖ ≤ coef (κ:=κ)/2*D.dur)
    {u : E × ℝ} (hu : u ∈ D.head) : score κ (D.center x) (D.endPt,0) ≤ score κ (D.center x) u := by
  rw [← sub_nonneg,D.score_rel]
  let b := D.center x-κ.m • D.endPt
  let c := min κ.a κ.A
  let z := u.1-D.endPt
  let t := u.2/κ.a
  have ha := κ.ha
  have hd : D.dur ≤ t := div_le_div_of_nonneg_right hu.2 ha.le
  have hz : ‖z‖ ≤ t := by
    apply (le_div_iff₀ ha).mpr
    have h := (D.chord D.inV (Or.inl hu) D.end_mem (D.nonneg (Or.inl hu))).1
    change κ.a*‖D.endPt-u.1‖ ≤ u.2-0 at h
    rwa [sub_zero,norm_sub_rev,mul_comm] at h
  have hc : 0 < c := cpos
  have hi : ⟪b,z⟫ ≤ c/2*t*t := (real_inner_le_norm b z).trans (mul_le_mul
    (hx.trans (mul_le_mul_of_nonneg_left hd (half_pos hc).le)) hz (norm_nonneg _)
      (mul_nonneg (half_pos hc).le (D.dpos.le.trans hd)))
  have h1 := mul_nonneg (sub_nonneg.mpr (show c ≤ κ.a from min_le_left _ _))
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hz 2))
  have h2 := mul_nonneg (sub_nonneg.mpr (show c ≤ κ.a+κ.m from min_le_right κ.a κ.A))
    (sq_nonneg ‖z‖)
  have h3 : u.2^2/(2*κ.a) = κ.a/2*t^2 := by unfold t; field_simp
  change 0 ≤ _ + κ.m/2*‖z‖^2-⟪b,z⟫
  linarith only [hi,h1,h2,h3]

lemma near : ∀ᶠ x in 𝓝 D.endPt, D.shift x ≤ D.dur ∧
    IsMinOn (score κ (D.center x)) D.K (D.linePt (D.shift x)) := by
  have hs : Continuous D.shift := by unfold shift;fun_prop
  have hc : Continuous (fun x => ‖D.center x-κ.m • D.endPt‖) := by
    simp_rw [D.center_eq]
    fun_prop
  have hz : D.shift D.endPt = 0 := by simp [shift]
  have ht : D.shift D.endPt < D.dur := hz.trans_lt D.dpos
  have he : ‖D.center D.endPt-κ.m • D.endPt‖ < coef (κ:=κ)/2*D.dur := by
    rw [D.center_eq,hz,sub_self,mul_zero,zero_smul,add_zero,norm_zero]
    exact mul_pos (half_pos cpos) D.dpos
  filter_upwards [hs.continuousAt.tendsto.eventually_lt_const ht,
    hc.continuousAt.tendsto.eventually_lt_const he] with x hx hx'
  refine ⟨hx.le,isMinOn_iff.mpr ?_⟩
  intro u hu
  rcases hu with hu|hu
  · have h := D.line_le x (le_refl (0:ℝ))
    rw [show D.linePt 0=(D.endPt,0) by simp [linePt,back]] at h
    exact h.trans (D.head_ge hx'.le hu)
  obtain ⟨t,ht,rfl⟩ := hu
  have h := D.line_le x (sub_nonneg.mpr (show t ≤ D.dur from ht.2))
  rwa [D.edge_param (D.dur-t),sub_sub_cancel] at h

variable [FiniteDimensional ℝ E] [CompleteSpace E]

lemma local_quadratic :
    ∀ᶠ x in 𝓝 D.endPt,
      D.trace.objective.g x = x-D.back (D.shift x) ∧
      D.trace.objective.f x = κ.a/2*D.shift x^2 + ‖x-D.back (D.shift x)‖^2/2 := by
  filter_upwards [D.near] with x h
  have ha := D.C.pos
  have hh := D.trace.at_score_min (g:=x-D.back (D.shift x))
    (D.line_mem ⟨D.shift_nn x,h.1⟩) h.2
  rw [show (D.linePt (D.shift x)).1+(x-D.back (D.shift x)) = x by
    simp [linePt]] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  change (κ.a*D.shift x)^2/(2*κ.a)+_ = _
  field_simp

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
lemma parabola {x : E} {s : ℝ} (hs : 0 ≤ s) :
    κ.a/2*(D.shift x)^2 + ⟪x-D.back (D.shift x), D.back s-D.back (D.shift x)⟫ +
      κ.a/2*‖D.back s-D.back (D.shift x)‖^2 ≤ κ.a/2*s^2 := by
  have he : D.back s-D.back (D.shift x) = (D.shift x-s) • D.T := by unfold back;module
  rw [he,real_inner_smul_right,norm_smul,Real.norm_eq_abs,D.unit,mul_one,sq_abs,
    show x-D.back (D.shift x)=x-D.endPt+D.shift x • D.T by unfold back;abel,
    inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,D.unit]
  linarith only [D.opt_shift x hs]

lemma strong_local : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ ball D.endPt δ, ∀ y ∈ ball D.endPt δ,
    D.trace.objective.f x+⟪D.trace.objective.g x,y-x⟫+κ.a/(1+κ.a)/2*‖y-x‖^2 ≤
      D.trace.objective.f y := by
  obtain ⟨δ,hδ,hm⟩ := Metric.eventually_nhds_iff.mp D.local_quadratic
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy
  rw [(hm hx).1,(hm hx).2,(hm hy).2]
  let u := D.back (D.shift x)
  let v := D.back (D.shift y)
  have hq := quadratic_sum D.C.pos (y-x) (v-u) 0
  rw [sub_zero,sub_zero] at hq
  have hp := D.parabola (x:=x) (D.shift_nn y)
  have ht := norm_add_sq_real (x-u) (y-x-(v-u))
  rw [show x-u+(y-x-(v-u))=y-v by abel,inner_sub_right] at ht
  unfold u v at hq ht
  linarith only [hp,hq,ht]

end Tail

variable [FiniteDimensional ℝ E] [CompleteSpace E]
theorem Tail.basin (D : Tail E κ r) : Basin D.trace.objective κ.p D.endPt where
  pos := κ.pl_pos
  low := D.growth
  zero := D.trace.zero_at_end (k:=(D.endPt,0)) D.end_mem rfl
  pl := D.trace.objective_pl
  inner := D.strong_local
end PL01.Family
