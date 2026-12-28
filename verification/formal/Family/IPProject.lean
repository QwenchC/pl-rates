import Family.IPSimplex
/-! At the unit PL constant the descending map is a metric projection. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp


namespace UnitCase
variable {F : Smooth E}

structure Valid (F : Smooth E) : Prop where
  pl : PL F 1
  nn : ∀ x, 0 ≤ F.f x

namespace Valid
variable (h : Valid F)
include h

lemma eqs (x : E) : 2*F.f x = ‖F.g x‖^2 ∧ F.f (x-F.g x)=0 := by
  have hh := upper_quad F x (x-F.g x)
  rw [sub_self,norm_zero] at hh
  constructor <;> linarith only [h.pl x,h.nn (x-F.g x),hh]

lemma near (x : E) {y : E} (hy : F.f y=0) : ‖F.g x‖^2 ≤ ‖x-y‖^2 := by
  have he := (h.eqs y).1
  rw [hy,mul_zero] at he
  have hz : F.g y=0 := norm_eq_zero.mp (by nlinarith only [he])
  have hh := upper_quad F y x
  rw [hy,hz,norm_zero,sub_zero] at hh
  linarith only [hh,(h.eqs x).1]

omit h [CompleteSpace E] in
private lemma stem {t : ℝ} (ht : 0 < t) (ht' : t < 1) (g v : E)
    (h1 : ‖g‖^2 ≤ ‖t • v‖^2) (h2 : ‖v‖^2 ≤ ‖g+(1-t) • v‖^2) :
    g = t • v := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_pow] at h1
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr ht'),mul_pow] at h2
  suffices he : ‖g-t • v‖^2 ≤ 0 by
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [he]))
  apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr ht')
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos ht,mul_pow]
  linarith only [h1,mul_le_mul_of_nonneg_left h2 ht.le]

lemma ray (x : E) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ u, F.g x=t • F.g u ∧ u-F.g u=x-F.g x := by
  obtain ⟨J⟩ := Inverse.exists_inv F (sub_pos.mpr ht') (sub_lt_self 1 ht)
  let u := J.P x
  have he : u-x=(1-t) • F.g u := J.center _
  have hy : x-(u-F.g u)=t • F.g u := by
    rw [show x-(u-F.g u)=F.g u-(u-x) by abel,he,sub_smul,one_smul]
    abel
  have h1 := h.near x (h.eqs u).2
  have h2 := h.near u (h.eqs x).2
  rw [hy] at h1
  rw [show u-(x-F.g x)=F.g x+(u-x) by abel,he] at h2
  have heq := stem ht ht' _ _ h1 h2
  exact ⟨u,heq,by rw [heq,←hy];abel⟩

lemma normal (x : E) {y : E} (hy : F.f y=0) :
    ⟪F.g x,y-(x-F.g x)⟫ ≤ 0 := by
  let d := y-(x-F.g x)
  have h1 (n : ℕ) : ⟪F.g x,d⟫ ≤ time n*(‖d‖^2/2) := by
    obtain ⟨u,g,e⟩ := h.ray x (time_pos n) (time_lt n)
    have hu : u-y=F.g u-d := by unfold d;rw [←e];abel
    have hh := h.near u hy
    rw [hu,norm_sub_sq_real] at hh
    rw [g,real_inner_smul_left]
    linarith only [mul_le_mul_of_nonneg_left hh (time_pos n).le]
  have h2 := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (time_lim.mul_const (‖d‖^2/2)) h1
  rwa [zero_mul] at h2

theorem zero_set : {x | F.f x=0} =
    {y | ∀ x, ⟪F.g x,y-(x-F.g x)⟫ ≤ 0} := by
  ext y
  refine ⟨fun hy x => h.normal x hy, ?_⟩
  intro hy
  have hh := hy y
  rw [sub_sub_cancel,real_inner_self_eq_norm_sq] at hh
  change F.f y=0
  linarith only [(h.eqs y).1,h.nn y,hh]

theorem convex : Convex ℝ {x | F.f x=0} := by
  rw [h.zero_set]
  intro x hx y hy a b ha hb hsum u
  have e (v : E) : a • x+b • y-v=a • (x-v)+b • (y-v) := by
    simp only [smul_sub]
    rw [show a • x-a • v+(b • y-b • v)=a • x+b • y-(a • v+b • v) by abel,
      ←add_smul,hsum,one_smul]
  rw [e,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx u))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy u))

omit h in
lemma closed : IsClosed {x | F.f x=0} := by
  have hc : Continuous F.f := continuous_iff_continuousAt.mpr
    (fun x => (F.grad x).continuousAt)
  exact isClosed_eq hc continuous_const

theorem projection (x : E) : F.f (x-F.g x)=0 ∧
    ∀ y, F.f y=0 → 2*F.f x + ‖y-(x-F.g x)‖^2 ≤ ‖x-y‖^2 := by
  refine ⟨(h.eqs x).2, fun y hy => ?_⟩
  rw [show x-y=F.g x-(y-(x-F.g x)) by abel,norm_sub_sq_real (F.g x)]
  linarith only [h.normal x hy,(h.eqs x).1]
