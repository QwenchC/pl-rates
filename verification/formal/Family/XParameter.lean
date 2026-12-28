import Family.Mark
import Family.Global
/-! Transformed curvature constants and inverse envelope coordinates. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

def tilt (α p : ℝ) := (1-α)*p/(1-α*p)
def adjusted (α h : ℝ) := (h-α)/(1-α)

structure Lag (α : ℝ) : Prop where
  pos : 0 < α
  lt : α < 1

namespace Lag
variable (C : Lag α)
include C

lemma gap : 0 < 1-α := sub_pos.mpr C.lt
lemma den (hp : p ≤ 1) : 0 < 1-α*p :=
  sub_pos.mpr ((mul_le_of_le_one_right C.pos.le hp).trans_lt C.lt)
lemma ident (hp : p ≤ 1) : (1-α*p)*tilt α p=(1-α)*p := by
  rw [tilt,mul_div_cancel₀ _ (C.den hp).ne']
lemma reverse (hp : p ≤ 1) : 1-α+α*tilt α p=(1-α)/(1-α*p) := by
  rw [eq_div_iff (C.den hp).ne']
  linear_combination α*C.ident hp
lemma reverse_pos (hp : p ≤ 1) : 0 < 1-α+α*tilt α p := by
  rw [C.reverse hp]
  exact div_pos C.gap (C.den hp)

lemma mono (hle : ℓ ≤ p) (hp : p ≤ 1) : tilt α ℓ ≤ tilt α p := by
  rw [tilt,tilt,div_le_div_iff₀ (C.den (hle.trans hp)) (C.den hp)]
  linarith only [mul_nonneg C.gap.le (sub_nonneg.mpr hle)]

lemma range (H : Valid p ℓ) : Valid (tilt α p) (tilt α ℓ) := by
  refine ⟨div_pos (mul_pos C.gap H.hp) (C.den H.hp'),?_,?_,C.mono H.hl' H.hp'⟩
  · rw [tilt,div_le_one (C.den H.hp')]
    linarith only [H.hp']
  · refine le_trans ?_ (C.mono H.hl (H.hl'.trans H.hp'))
    rw [tilt,le_div_iff₀ (C.den (by norm_num : (-1:ℝ)≤1))]
    linarith only [C.pos]

lemma strength (hl : -1 ≤ ℓ) (hu : ℓ ≤ 1) :
    0 ≤ (1-α)+(1+α)*tilt α ℓ := by
  have hj := C.mono hl hu
  have ht : (1+α)*tilt α (-1) = -(1-α) := by simpa using C.ident (show (-1:ℝ)≤1 by norm_num)
  linarith only [ht,mul_le_mul_of_nonneg_left hj (by linarith only [C.pos] : 0≤1+α)]

lemma shift : adjusted α h * (1-α)=h-α := div_mul_cancel₀ _ C.gap.ne'

end Lag

/-- The inverse step need only be checked on the graph of the gradient. -/
structure Relates (α : ℝ) (F G : Smooth E) : Prop where
  lag : Lag α
  val : ∀ x, G.f (x-α • F.g x)=(1-α)*(F.f x-α/2*‖F.g x‖^2)
  vec : ∀ x, G.g (x-α • F.g x)=(1-α) • F.g x

theorem Relates.step (D : Relates α F G) (x : E) (h : ℝ) :
    PL01.step G (adjusted α h) (x-α • F.g x)=x-h • F.g x := by
  rw [PL01.step,D.vec,smul_smul,D.lag.shift]
  module

end Relative
end PL01.Family
