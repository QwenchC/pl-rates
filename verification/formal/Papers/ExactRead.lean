import Papers.InverseSlope
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Saturated
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {F G : Smooth E} {x y : E}

def up (F : Smooth E) (α : ℝ) (x : E) := x-α • F.g x

structure Transfer (F G : Smooth E) (α p ℓ h : ℝ) (x y : E) : Prop where
  ad : Admissible G (tilt α p) (tilt α ℓ)
  val : ∀ z,G.f (up F α z)=(1-α)*(F.f z-α/2*‖F.g z‖^2)
  grad : ∀ z,G.g (up F α z)=(1-α) • F.g z
  start : 0<G.f (up F α x)
  land : up F α y=step G (adjusted α h) (up F α x)
  read : up F α y=x-h • F.g x
  hit : G.f (up F α y)=rate (tilt α p) (tilt α ℓ) (adjusted α h)*G.f (up F α x)
  diff : DifferentiableAt ℝ F.g x → DifferentiableAt ℝ G.g (up F α x)

lemma sharp_raise (H : Valid p ℓ) (C : Lag α) (J : Inverse F α)
    (U : Admissible F p ℓ) (hx : 0<F.f x)
    (hw : weighted p ℓ h α=(h*e)^2) (hs : Step F.g h e x y)
    (hy : F.f y=price p ℓ h α*F.f x) : Transfer F (raised J) α p ℓ h x y := by
  let u := x-h • F.g x
  have h1 := J.upper u y
  have h2 : J.f u ≤ price p ℓ h α*budget F α x := price_bound C H J U.pl U.lower U.nn x h
  have h3 : ‖y-u‖^2/(2*α) ≤ price p ℓ h α*(α/2*‖F.g x‖^2) := by
    have h4 := pow_le_pow_left₀ (norm_nonneg _) hs 2
    rw [mul_pow,mul_pow,sq_abs,← mul_pow,← hw,weighted] at h4
    rw [div_le_iff₀ (by have := C.pos;positivity)]
    unfold u
    linarith only [h4]
  unfold budget at h2
  have eq1 : F.f y=J.f u+‖y-u‖^2/(2*α) := le_antisymm h1 (by linarith only [h2,h3,hy])
  have eq2 : J.f u=price p ℓ h α*(F.f x-α/2*‖F.g x‖^2) :=
    le_antisymm h2 (by linarith only [h1,h3,hy])
  have eq3 : up F α y=u := by
    rw [up,strict_inverse J u y eq1]
    exact sub_eq_iff_eq_add.mpr (J.eqn u)
  have T := raised_relates J
  refine ⟨⟨raised_pl J H U.pl,raised_strong J (H.hl'.trans H.hp') U.lower,raised_nn J U.nn,?_⟩,
    T.val,T.vec,?_,eq3.trans (T.step x h).symm,eq3,?_,differential J⟩
  · obtain ⟨o,ho⟩ := U.attains
    refine ⟨up F α o,?_⟩
    rw [up,T.val,grad_zero F U.nn ho,ho,norm_zero]
    ring
  · rw [up,T.val]
    apply mul_pos C.gap
    linarith only [mul_pos C.gap hx,mul_le_mul_of_nonneg_left (F.descent U.nn x) C.pos.le]
  rw [eq3,T.undo J,eq2,up,T.val,price]
  ring

theorem lift (H : Valid p ℓ) (C : Shift α) (he : 0≤e) (U : Admissible F p ℓ)
    (hx : 0<F.f x) (hw : weighted p ℓ h α=(h*e)^2) (hs : Step F.g h e x y)
    (hy : F.f y=factorSq p ℓ h e*F.f x) :
    ∃ G, Transfer F G α p ℓ h x y := by
  rw [C.solves H he hw] at hy
  rcases C.nn.eq_or_lt with ha|ha
  · subst α
    have hz : h*e=0 := sq_eq_zero_iff.mp (by rw [← hw,weighted];ring)
    have ht : |h| *e=0 := by rw [← abs_of_nonneg he,← abs_mul,hz,abs_zero]
    rw [Step,ht,zero_mul,norm_le_zero_iff,sub_eq_zero] at hs
    refine ⟨F,?_⟩
    constructor <;> simp [tilt,up,adjusted,step,U,hx,hs]
    simpa [price,tilt,adjusted,hs] using hy
  obtain ⟨J⟩ := Inverse.exists_inv F ha C.lt
  exact ⟨_,sharp_raise H ⟨ha,C.lt⟩ J U hx hw hs hy⟩

end Relative.Saturated
end PL01.Family
