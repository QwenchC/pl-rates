import PL01.Strong
import PL01.Envelope
/-! Composite PL objectives with a convex term specified on its effective domain. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- The regularizer has finite value r on D and extended value +∞ elsewhere. -/
structure Split (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] where
  f : Smooth E
  D : Set E
  r : E → ℝ

namespace Split
variable (A : Split E) {p ℓ β : ℝ} {x y : E}

def epi := {w : E × ℝ | w.1 ∈ A.D ∧ A.r w.1 ≤ w.2}
def F (x : E) := A.f.f x + A.r x
def Sub (x v : E) := ∀ y ∈ A.D, A.r x + ⟪v,y-x⟫ ≤ A.r y
def ProxCost (β : ℝ) (x y : E) := A.r y + ⟪A.f.g x,y-x⟫ + β/2 * ‖y-x‖^2
def Update (β : ℝ) (x y : E) :=
  x ∈ A.D ∧ y ∈ A.D ∧ IsMinOn (A.ProxCost β x) A.D y

/-- Constants are normalized by the smoothness bound. The target is zero. -/
structure Data (p ℓ : ℝ) : Prop where
  hp : 0 < p
  low : Strong A.f ℓ
  cvx : ConvexOn ℝ A.D A.r
  closed : IsClosed A.epi
  nn : ∀ x ∈ A.D, 0 ≤ A.F x
  pl : ∀ x ∈ A.D, ∀ v, A.Sub x v → 2*p*A.F x ≤ ‖A.f.g x+v‖^2

variable {A}
theorem Update.sub (h : A.Update β x y) (hc : ConvexOn ℝ A.D A.r) :
    A.Sub y (β • (x-y) - A.f.g x) := by
  intro z hz
  rw [← sub_nonneg]
  apply along_line (C := β/2 * ‖z-y‖^2)
  intro t ht ht'
  have hh := isMinOn_iff.mp h.2.2 _ (hc.1 h.2.1 hz (sub_nonneg.mpr ht') ht.le (sub_add_cancel 1 t))
  have hr := hc.2 h.2.1 hz (sub_nonneg.mpr ht') ht.le (sub_add_cancel 1 t)
  simp only [ProxCost, smul_eq_mul, show (1-t) • y + t • z = y+t • (z-y) by module,
    show y + t • (z-y) - x = y-x + t • (z-y) by abel,
    inner_add_right, real_inner_smul_right, norm_add_sq_real, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht] at hh hr
  rw [inner_sub_left, real_inner_smul_left, ← neg_sub y x, inner_neg_left]
  linarith only [hh,hr]

theorem Update.of_sub (hb : 0 ≤ β) (hx : x ∈ A.D) (hy : y ∈ A.D)
    (h : A.Sub y (β • (x-y) - A.f.g x)) : A.Update β x y := by
  refine ⟨hx,hy,isMinOn_iff.mpr ?_⟩
  intro z hz
  specialize h z hz
  rw [inner_sub_left,real_inner_smul_left,← neg_sub y x,inner_neg_left] at h
  unfold ProxCost
  rw [show z-x = y-x+(z-y) by abel,norm_add_sq_real,inner_add_right]
  linarith only [h,mul_nonneg hb (sq_nonneg ‖z-y‖)]

theorem Update.pl (h : A.Update β x y) (H : A.Data p ℓ) :
    2*p*A.F y ≤ ‖A.f.g y-A.f.g x-β • (y-x)‖^2 := by
  have v := H.pl y h.2.1 _ (h.sub H.cvx)
  rw [show A.f.g y + (β • (x-y)-A.f.g x) = A.f.g y-A.f.g x-β • (y-x) by module] at v
  exact v

end Split
end PL01.Family.PG
