import Papers.TurnStable
import Papers.SmoothCorridor
import Family.FullLine
/-! Smooth four-dimensional examples with a unique line minimizer at every step. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Remote
open ContinuousLinearMap
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [CompleteSpace E] [CompleteSpace V]
variable {q p p' ℓ t s δ a b r : ℝ} {x y : E}

lemma translated {F : Smooth Plane} {x : Plane}
    (A : Admissible F p ℓ) (hp : 0 < p) (hx : 0 < F.f x)
    (hreg : ContDiff ℝ ∞ F.f) (hq : q ∈ Ioo (0:ℝ) 1)
    (hs : ∀ t : ℝ, q*F.f x ≤ F.f (step F t x)) :
    ∃ D : Seed p ℓ q, ContDiff ℝ ∞ D.fun0.f := by
  let V : Smooth Plane := {
    f := fun y => F.f (y+x)
    g := fun y => F.g (y+x)
    grad := fun y => by
      apply hasGradientAt_iff_hasFDerivAt.mpr
      have hh := (F.grad (y+x)).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜:=ℝ) y).add_const x)
      simpa [Function.comp_def] using hh
    lip := fun y z => by simpa only [add_sub_add_right_eq_sub] using F.lip (y+x) (z+x) }
  have hA : Admissible V p ℓ := by
    obtain ⟨u,hu⟩ := A.attains
    refine ⟨fun y => A.pl _,?_,fun y => A.nn _,u-x,by simp [V,hu]⟩
    intro y z
    simpa only [V,add_sub_add_right_eq_sub] using A.lower (y+x) (z+x)
  have hr : 0 < ‖F.g x‖ := by
    have hv := (mul_pos (mul_pos (by norm_num) hp) hx).trans_le (A.pl x)
    exact (norm_nonneg _).lt_of_ne (by intro h;rw [← h] at hv;norm_num at hv)
  let e := (-‖F.g x‖⁻¹) • F.g x
  refine ⟨⟨V,e,‖F.g x‖,?_,hr,?_,?_,hA,?_,hq⟩,hreg.comp (contDiff_id.add contDiff_const)⟩
  · simp [e,norm_smul,hr.ne']
  · simpa only [V,zero_add] using hx
  · simp [V,e,smul_smul,hr.ne']
  intro t
  have he : V.f (t • e)=F.f (step F (t/‖F.g x‖) x) := by
    change F.f (t • e + x)=_
    unfold e
    rw [smul_smul,mul_neg,neg_smul,add_comm,← sub_eq_add_neg,step,div_eq_mul_inv]
  rw [he]
  change q*F.f (0+x) ≤ _
  rw [zero_add]
  exact hs _

lemma smooth_seed (k : Param) (hp : 0 < p) (hpk : p < k.p)
    (hq : 0 < q) (hQ : q < optimumAt k) :
    ∃ D : Seed p k.lower q, ContDiff ℝ ∞ D.fun0.f := by
  let C := zig k
  let D := C.cutTail axes 1
  let z := C.iteratePt axes 0
  let F := C.finite axes 1
  have hx : 0 < F.f z := by
    unfold F z
    rw [(C.finite_hit axes (Nat.zero_le 1)).2]
    have := k.ha
    positivity
  have hs (h : ℝ) : optimumAt k*F.f z + k.p/2*‖(starStep k-h) • F.g z‖^2 ≤
      F.f (step F h z) := by
    have hh := C.saddle_last axes (zig_cos k) 0 h
    rw [← C.finite_trajectory axes (le_refl 1),C.finite_ratio axes 1,pow_one] at hh
    exact hh
  obtain ⟨G,ha,hx',hc⟩ := Gauss.search D.basin D.trace.objective_lower hp hpk hx hq hQ hs
  exact translated ⟨ha.pl,ha.low,ha.nn,ha.unique.exists⟩ hp hx'
    (contDiff_iff_contDiffAt.mpr fun x => (ha.analytic x).contDiffAt)
    ⟨hq,hQ.trans (optimum_mem k).2⟩ hc

theorem smooth_realizes (hi : Interior p ℓ) (hl : ℓ < 0)
    (hq : q ∈ Ioo 0 (optimum p ℓ)) : SmoothOrbit p ℓ q := by
  rw [optimum_interior hi] at hq
  obtain ⟨k,hp,he,hQ⟩ := improve_param (param hi) hq.2
  rw [param_p] at hp
  rw [param_lower] at he
  obtain ⟨r,hr,hk⟩ := exists_between hp
  have hs := smooth_seed k (hi.hp.trans hr) hk hq.1 hQ
  rw [he] at hs
  obtain ⟨D,hd⟩ := hs
  exact seed_to_smooth D hd hi.hp hi.hp' hr hl

variable {L μ ν : ℝ} {I : Set ℝ}

def SmoothRun (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L μ ν q : ℝ) (I : Set ℝ) : Prop :=
  ∃ (f : E → ℝ) (g : E → E) (x : ℕ → E),
    ContDiff ℝ ∞ f ∧ Objective f g L μ 0 ∧ Lower f g ν ∧ (∃ u, f u=0) ∧ 0 < f (x 0) ∧
      ∀ i : ℕ, (∀ y, LineMove f g I (x i) y ↔ y=x (i+1)) ∧ f (x i)=q^i*f (x 0)

lemma scale_smooth (H : Range L μ ν) (h : SmoothOrbit (μ/L) (ν/L) q) (hI : Ioi 0 ⊆ I) :
    SmoothRun Four L μ ν q I := by
  obtain ⟨F,x,A,hreg,hx,hh⟩ := h
  obtain ⟨u,hu⟩ := A.attains
  have hL := H.pos
  refine ⟨_,_,x,contDiff_const.mul hreg,scale_obj hL A.pl A.nn,scale_lower hL A.lower,⟨u,by rw [hu,mul_zero]⟩,
    mul_pos hL hx,?_⟩
  intro i
  obtain ⟨hv,⟨t,ht,he⟩,hs⟩ := hh i
  have he' : x (i+1)=gd (t/L) (fun y => L • F.g y) (x i) := by
    rw [unscale hL,div_mul_cancel₀ _ hL.ne',he]
  have hi : t/L ∈ I := hI (div_pos ht hL)
  refine ⟨?_,by rw [hv,mul_left_comm]⟩
  intro y
  constructor
  · rintro ⟨s,_,rfl,hm⟩
    have hn := hm _ hi
    rw [← he',unscale hL] at hn
    rw [unscale hL]
    exact of_not_not (fun hne => (hs _ hne).not_ge (le_of_mul_le_mul_left hn hL))
  rintro rfl
  refine ⟨t/L,hi,he',?_⟩
  intro s _
  rw [unscale hL]
  apply mul_le_mul_of_nonneg_left _ hL.le
  by_cases hh : step F (s*L) (x i) = x (i+1)
  · rw [hh]
  exact (hs _ hh).le

theorem smooth_line (H : Range L μ ν) (hp : μ < L) (hl : ν < 0)
    (hq : q ∈ Ioo 0 (lineRate L μ ν)) (hI : Ioi 0 ⊆ I) : SmoothRun Four L μ ν q I := by
  have hi := Range.valid H
  have hν := div_neg_of_neg_of_pos hl H.pos
  have hi' : Interior (μ/L) (ν/L) :=
    ⟨hi.hp,(div_lt_one H.pos).mpr hp,hi.hl,hν.trans hi.hp⟩
  exact scale_smooth H (smooth_realizes hi' hν hq) hI


end PL01.Family.Remote
