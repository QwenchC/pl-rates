import Papers.DahliaUnits
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Physical
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

open Oracle Slate
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {L μ z H h b δ : ℝ} {f : E → ℝ} {g : E → E} {x₀ : E}

def value (F : Smooth E) (L z : ℝ) (x₀ x : E) := L*F.f (x+ -x₀)+z
def gradient (F : Smooth E) (L : ℝ) (x₀ x : E) := L • F.g (x+ -x₀)

lemma realize (h : Lift.convexPL (μ/L) F) (hL : 0<L) (z : ℝ) (x₀ : E) :
    Class (value F L z x₀) (gradient F L x₀) L μ z := by
  let G := center F (-x₀)
  have H := centered h (-x₀)
  have hg := scale_obj hL H.2.1 (fun x => H.2.2.1 (mem_range_self x))
  refine ⟨⟨?_,hg.lip,?_,?_⟩,⟨convex_univ,?_⟩,?_,?_⟩
  · intro x
    exact hasGradientAt_iff_hasFDerivAt.mpr ((hg.grad x).hasFDerivAt.add_const z)
  · intro x
    exact le_add_of_nonneg_left (hg.lower x)
  · intro x
    rw [value,add_sub_cancel_right]
    simpa only [sub_zero,center,gradient] using hg.pl x
  · intro x hx y hy a b ha hb he
    have hi : G.f (a • x+b • y)≤a*G.f x+b*G.f y :=
      ((convex_equiv G).mp H.1).2 hx hy ha hb he
    change L*G.f (a • x+b • y)+z≤a*(L*G.f x+z)+b*(L*G.f y+z)
    linear_combination L*hi - z*he
  · rintro _ ⟨x,rfl⟩
    exact le_add_of_nonneg_left (hg.lower x)
  intro b hb
  have he : (b-z)/L≤0 := by
    apply h.2.2.2
    rintro _ ⟨y,rfl⟩
    have hs : b≤value F L z x₀ (y+x₀) := hb (mem_range_self _)
    rw [value,← sub_eq_add_neg,add_sub_cancel_right] at hs
    rw [div_le_iff₀ hL]
    linarith
  rw [div_le_iff₀ hL,zero_mul] at he
  exact sub_nonpos.mp he

end PL01.Family.TwoQuery.Physical
