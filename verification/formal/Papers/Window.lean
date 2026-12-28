import Papers.ScaledMargin
import Papers.SmoothLine
/-! A local two-plane model with exact contact locations and a strictly feasible exterior. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q : ℝ} 
variable {K L : ℝ}
variable {σ ε : ℝ}
variable [CompleteSpace V] {W : V →L[ℝ] E}
open ContinuousLinearMap

open Remote

structure Window (p ℓ H Q θ : ℝ) where
  hp : p ∈ Ioo (0:ℝ) 1
  hl : ℓ ∈ Ico (-1:ℝ) 0
  hH : 0 < H
  hQ : Q ∈ Ioo (0:ℝ) 1
  e : Plane
  unit : ‖e‖=1
  r : ℝ
  pos : 0 < r
  cost : ℝ
  start : 0 < cost
  rad : ℝ
  A : Smooth Plane
  a : ℝ
  hA : a ∈ Ioo (0:ℝ) 1
  p' : ℝ
  hpl : p < a*p'
  hpos : 0 < p'
  good : Admissible A p' ℓ
  outer_start : cost < a*A.f 0
  outer_line : ∀ t : ℝ, Q*cost < a*A.f (t • e)
  f : Tilt Four Plane → Four → ℝ
  g : Tilt Four Plane → Four → Four
  model : ∀ T, Local p ℓ 1 (f T) (g T)
  exterior : ∀ T v, rad < ‖v‖ → f T v=a*A.f (T.mix 1 v)
  center : ∀ T, T.e=e → f T 0=cost ∧ ‖(-r) • T.u-g T 0‖≤θ*‖g T 0‖
  enter : ∀ T v, T.mix 1 v=0 → v ≠ 0 → cost < f T v
  leave : ∀ T, T.e=e → f T ((H*r) • T.u)=Q*cost ∧
    ∀ t : ℝ, t ≠ H*r → Q*cost < f T (t • T.u)

lemma limits {σ : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) (hs : σ ∈ Ioo (0:ℝ) 1)
    (hl : ℓ < 0) (hR : 0 < R) : ∃ ε K d, Limits ℓ σ R ε K d c := by
  let d := min σ (-ℓ)
  have hd : 0 < d := lt_min hs.1 (neg_pos.mpr hl)
  exact ⟨c/32,d^2/(32*R^2),d,⟨hd,(min_le_left ..).trans hs.2.le⟩,
    min_le_left .., min_le_right ..,by positivity,by field_simp;exact le_rfl,
    ⟨div_pos hc.1 (by norm_num),le_rfl⟩,by linarith [hc.2]⟩

lemma mix_axis (T : Tilt Four Plane) (t : ℝ) :
    T.mix 1 (t • T.u) = t • T.e ∧ residual (T.mix 1) (t • T.u) = 0 := by
  rw [residual_at,← T.adjoint_one, map_smul,T.mix_co, map_smul,sub_self]
  exact ⟨rfl,rfl⟩

end PL01.Family.Ties
