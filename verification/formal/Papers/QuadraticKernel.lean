import Papers.QuadraticData
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Quadratic
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {F G : Smooth E} {x y : E} {c : ℝ} {V : ℕ → E} {R : E → E}

open Metric Submodule
variable {A : E →ₗ[ℝ] E}
variable {q : ℝ} {o : E} {N : ℕ}

abbrev support (A : E →ₗ[ℝ] E) := (LinearMap.ker A)ᗮ

lemma symmetric (Q : Hessian F A) (x y : E) : ⟪A x,y⟫=⟪A y,x⟫ := by
  have h := taylor Q x y
  rw [add_comm x y,taylor Q y x] at h
  have hv (u : E) := taylor Q 0 u
  have hg (u : E) := Q 0 u
  simp only [zero_add] at hv hg
  rw [hg x,hg y,inner_add_left,inner_add_left] at h
  linarith only [h,hv x,hv y]

lemma range_mem (Q : Hessian F A) (x : E) : A x∈support A := by
  rw [support,mem_orthogonal']
  intro v hv
  rw [symmetric Q,LinearMap.mem_ker.mp hv,inner_zero_left]

lemma difference (Q : Hessian F A) (x y : E) : A (x-y)=F.g x-F.g y := by
  rw [eq_sub_iff_add_eq,add_comm,← Q y (x-y),add_sub_cancel]

lemma min_grad (hn : ∀ u, 0≤F.f u) (ho : F.f o=0) : F.g o=0 := by
  have h := F.descent hn o
  rw [ho,mul_zero] at h
  exact norm_eq_zero.mp (by nlinarith only [h])

lemma coercive (Q : Hessian F A) (hp : 0<p) (hp' : PL F p) (hl : Strong F ℓ)
    (hn : ∀ z, 0≤F.f z) (ho : F.f o=0) {v : E} (hv : v∈support A) :
    p*‖v‖^2≤⟪A v,v⟫ := by
  obtain ⟨w,hw,hc⟩ := growth hp hp' hl hn (o+v)
  have hh : w-o∈LinearMap.ker A := by
    rw [LinearMap.mem_ker,difference Q,min_grad hn ho,min_grad hn hw,sub_self]
  have he := (mem_orthogonal _ v).mp hv (w-o) hh
  rw [taylor Q o v,ho,min_grad hn ho,inner_zero_left,zero_add,zero_add] at hc
  rw [← sub_sub, norm_sub_sq_real,he] at hc
  linarith only [hc,mul_nonneg hp.le (sq_nonneg ‖w-o‖)]

end Relative.Quadratic
end PL01.Family
