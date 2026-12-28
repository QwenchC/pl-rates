import PL01.Tail
/-! The finite construction grows at least quadratically and is genuinely
strongly convex in a neighborhood of its last point. -/
open Set Real Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a p r : ℝ}

lemma hull_growth {S : Set (E × ℝ)} {o : E} (ha : 0 < a)
    (hs : ∀ v ∈ S, a/2*‖v.1-o‖^2 ≤ energy (1/2) v)
    (u : E × ℝ) (hu : u ∈ hull S) : a/2*‖u.1-o‖^2 ≤ energy (1/2) u := by
  let q := (1/2:ℝ) • u.1 + a • (u.1-o)
  let B := a/2*‖u.1-o‖^2 + 1/4*‖u.1‖^2
  have hh : ∀ v ∈ S, 0 ≤ (Form.slack (u.1,B) q).f v := by
    intro v hv
    have h := hs v hv
    unfold energy at h
    have h1 := sq_nonneg ‖v.1-u.1‖
    have h2 := mul_nonneg ha.le (sq_nonneg ‖v.1-o-(u.1-o)‖)
    rw [norm_sub_sq_real,real_inner_comm u.1 v.1] at h1
    rw [norm_sub_sq_real,real_inner_comm (u.1-o) (v.1-o)] at h2
    change 0 ≤ v.2-B-⟪q,v.1-u.1⟫
    unfold q B
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_sub_right (𝕜:=ℝ) u.1,
      real_inner_self_eq_norm_sq,show v.1-u.1=v.1-o-(u.1-o) by abel,inner_sub_right,
      real_inner_self_eq_norm_sq]
    linarith only [h,h1,h2]
  have he := Form.extend _ hh hu
  simp only [Form.slack,sub_self,inner_zero_right,sub_zero,B] at he
  unfold energy
  linarith only [he]

lemma quadratic_sum (ha : 0 < a) (x y o : E) :
    a/(1+a)/2*‖x-o‖^2 ≤ a/2*‖y-o‖^2+‖x-y‖^2/2 := by
  have ht := sq_nonneg ‖x-y-a • (y-o)‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at ht
  rw [show x-o = x-y+(y-o) by abel,norm_add_sq_real]
  field_simp
  linarith only [ht]

namespace Tail
variable (D : Tail E a r)
variable [FiniteDimensional ℝ E] [CompleteSpace E]

lemma growth (x : E) :
    a/(1+a)/2*‖x-D.endPt‖^2 ≤ D.trace.objective.f x := by
  have ha := D.C.pos
  have hv : ∀ v ∈ D.trace.S, a/2*‖v.1-D.endPt‖^2 ≤ energy (1/2) v := by
    rintro _ ⟨v,hv,rfl⟩
    have h := (D.chord D.inV hv D.end_mem (D.nonneg hv)).1
    simp only [sub_zero] at h
    rw [Trace.energy_tag]
    change a/2*‖v.1-D.endPt‖^2 ≤ v.2^2/(2*a)
    apply (le_div_iff₀ (by positivity)).mpr
    have hz := pow_le_pow_left₀ (by positivity) h 2
    rw [norm_sub_rev] at hz
    linarith only [hz]
  let u := D.trace.lift.pt x
  have hu : u ∈ hull D.trace.S := D.trace.lift.mem x
  exact (quadratic_sum ha x u.1 D.endPt).trans
    (add_le_add (hull_growth ha hv _ hu) le_rfl)

end Tail
namespace Tail
variable (D : Tail E a r)
def back (s : ℝ) := D.endPt-s • D.T
def linePt (s : ℝ) := (D.back s,a*s)
def shift (x : E) := max 0 (-⟪x-D.endPt,D.T⟫/(1+a))
def center (x : E) := supportSlope (D.back (D.shift x)) (x-D.back (D.shift x))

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
    score a q u - score a q (D.endPt,0) = u.2^2/(2*a)+1/4*‖u.1-D.endPt‖^2-
      ⟪q-(1/2:ℝ) • D.endPt,u.1-D.endPt⟫ := by
  simp only [score,height,zero_pow (by decide : 2 ≠ 0),zero_div,norm_sub_sq_real,
    inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_self_eq_norm_sq,
    real_inner_comm D.endPt u.1]
  ring

lemma center_eq (x : E) : D.center x-(1/2:ℝ) • D.endPt =
    (x-D.endPt)+(D.shift x/2) • D.T := by
  unfold center supportSlope back
  module

lemma score_line (x : E) (t : ℝ) :
    score a (D.center x) (D.linePt t) - score a (D.center x) (D.endPt,0) =
      A a*t^2/2 + t*(⟪x-D.endPt,D.T⟫+D.shift x/2) := by
  have ha := D.C.pos
  rw [D.score_rel,D.center_eq]
  simp only [linePt,back,show D.endPt-t • D.T-D.endPt=-(t • D.T) by abel,norm_neg,norm_smul,
    Real.norm_eq_abs,D.unit,mul_one,sq_abs,inner_neg_right,real_inner_smul_right,
    inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  unfold A
  field_simp
  ring

lemma shift_nn (x : E) : 0 ≤ D.shift x := le_max_left _ _

lemma opt_shift (x : E) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (t-D.shift x)*(⟪x-D.endPt,D.T⟫+(1+a)*D.shift x) := by
  have ha := D.C.pos
  unfold shift
  rcases le_total (-⟪x-D.endPt,D.T⟫/(1+a)) 0 with hl|hl
  · rw [max_eq_left hl]
    rw [div_le_iff₀ (by positivity),zero_mul] at hl
    rw [sub_zero,mul_zero,add_zero]
    exact mul_nonneg ht (neg_nonpos.mp hl)
  rw [max_eq_right hl,mul_div_cancel₀ _ (by positivity),add_neg_cancel,mul_zero]

lemma line_le (x : E) {t : ℝ} (ht : 0 ≤ t) :
    score a (D.center x) (D.linePt (D.shift x)) ≤ score a (D.center x) (D.linePt t) := by
  have h := D.score_line x t
  have h' := D.score_line x (D.shift x)
  have hq := mul_nonneg (apos D.C.pos).le (sq_nonneg (t-D.shift x))
  unfold A at h h' hq
  linarith only [h,h',D.opt_shift x ht,hq]

lemma head_ge {x : E} (hx : ‖D.center x-(1/2:ℝ) • D.endPt‖^2 ≤ D.w^2/(2*a)) {u : E × ℝ}
    (hu : u ∈ D.head) : score a (D.center x) (D.endPt,0) ≤ score a (D.center x) u := by
  rw [← sub_nonneg,D.score_rel]
  let b := D.center x-(1/2:ℝ) • D.endPt
  have hb : ‖b‖^2 ≤ u.2^2/(2*a) := hx.trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ D.wpos.le hu.2 2) (mul_nonneg (by norm_num) D.C.pos.le))
  have hh := sq_nonneg ‖b-(1/2:ℝ) • (u.1-D.endPt)‖
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),
    real_inner_smul_right] at hh
  unfold b at hb hh
  linarith only [hb,hh]

lemma near : ∀ᶠ x in 𝓝 D.endPt, D.shift x ≤ D.dur ∧
    IsMinOn (score a (D.center x)) D.K (D.linePt (D.shift x)) := by
  have hs : Continuous D.shift := by unfold shift;fun_prop
  have hc : Continuous (fun x => ‖D.center x-(1/2:ℝ) • D.endPt‖^2) := by
    simp_rw [D.center_eq]
    fun_prop
  have hz : D.shift D.endPt = 0 := by simp [shift]
  have ht : D.shift D.endPt < D.dur := hz.trans_lt D.dpos
  have he : ‖D.center D.endPt-(1/2:ℝ) • D.endPt‖^2 < D.w^2/(2*a) := by
    rw [D.center_eq,hz,sub_self,zero_div,zero_smul,add_zero,norm_zero]
    have ha := D.C.pos
    have hw := D.wpos
    simpa using (show 0 < D.w^2/(2*a) by positivity)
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
      D.trace.objective.f x = a/2*D.shift x^2 + ‖x-D.back (D.shift x)‖^2/2 := by
  filter_upwards [D.near] with x h
  have ha := D.C.pos
  have hh := D.trace.at_score_min (g:=x-D.back (D.shift x))
    (D.line_mem ⟨D.shift_nn x,h.1⟩) h.2
  rw [show (D.linePt (D.shift x)).1+(x-D.back (D.shift x)) = x by
    simp [linePt]] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  change (a*D.shift x)^2/(2*a)+_ = _
  field_simp

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
lemma parabola {x : E} {s : ℝ} (hs : 0 ≤ s) :
    a/2*(D.shift x)^2 + ⟪x-D.back (D.shift x), D.back s-D.back (D.shift x)⟫ +
      a/2*‖D.back s-D.back (D.shift x)‖^2 ≤ a/2*s^2 := by
  have he : D.back s-D.back (D.shift x) = (D.shift x-s) • D.T := by unfold back;module
  rw [he,real_inner_smul_right,norm_smul,Real.norm_eq_abs,D.unit,mul_one,sq_abs,
    show x-D.back (D.shift x)=x-D.endPt+D.shift x • D.T by unfold back;abel,
    inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,D.unit]
  linarith only [D.opt_shift x hs]

lemma strong_local : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ ball D.endPt δ, ∀ y ∈ ball D.endPt δ,
    D.trace.objective.f x+⟪D.trace.objective.g x,y-x⟫+a/(1+a)/2*‖y-x‖^2 ≤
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

/-- Conditions sufficient for smoothing, with the minimum at o. -/
structure Basin [CompleteSpace E] (F : Smooth E) (p : ℝ) (o : E) : Prop where
  pos : 0 < p
  low : ∀ x, p/2*‖x-o‖^2 ≤ F.f x
  zero : F.f o = 0
  pl : PL F p
  inner : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ ball o δ, ∀ y ∈ ball o δ,
    F.f x+⟪F.g x,y-x⟫+p/2*‖y-x‖^2 ≤ F.f y

variable [FiniteDimensional ℝ E] [CompleteSpace E]
theorem Tail.basin (D : Tail E a r) : Basin D.trace.objective (a/(1+a)) D.endPt where
  pos := by have := D.C.pos; positivity
  low := D.growth
  zero := D.trace.zero_at_end (k:=(D.endPt,0)) D.end_mem rfl
  pl := D.trace.objective_pl
  inner := D.strong_local

#print axioms Tail.basin
end PL01
