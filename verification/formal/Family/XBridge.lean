import Family.XEquality
/-! Original-space realization of the transformed worst-case ratio. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

def price (p ℓ h α : ℝ) := rate (tilt α p) (tilt α ℓ) (adjusted α h)

def budget (F : Smooth E) (α : ℝ) (x : E) := F.f x-α/2*‖F.g x‖^2

theorem price_bound (C : Lag α) (H : Valid p ℓ) (J : Inverse F α)
    (pl : PL F p) (hf : Strong F ℓ) (hn : ∀ u, 0 ≤ F.f u) (x : E) (h : ℝ) :
    J.f (x-h • F.g x) ≤ price p ℓ h α*budget F α x := by
  have hd := raised_relates J
  have h1 := (exact_rate (C.range H) (adjusted α h)).upper (raised J)
    (raised_pl J H pl) (raised_strong J (H.hl'.trans H.hp') hf)
    (raised_nn J hn) (x-α • F.g x) 1
  rw [Function.iterate_one,pow_one,hd.step,hd.val] at h1
  apply le_of_mul_le_mul_left _ C.gap
  rw [mul_left_comm]
  exact h1

lemma Relates.undo (D : Relates α F G) (J : Inverse F α) (x : E) :
    G.f x=(1-α)*J.f x := by
  have h : J.P x-α • F.g (J.P x)=x := by
    change J.P x-α • J.g x=x
    rw [← J.center];abel
  have ht := D.val (J.P x)
  rw [h] at ht
  exact ht

theorem price_hit (C : Lag α) (H : Valid p ℓ) (h : ℝ) :
    ∃ (F : Smooth Plane) (J : Inverse F α) (x : Plane), PL F p ∧ Strong F ℓ ∧
    (∀ u, 0 ≤ F.f u) ∧ 0 < budget F α x ∧
    J.f (x-h • F.g x)=price p ℓ h α*budget F α x := by
  let τ := adjusted α h
  obtain ⟨G,y,hp,hg,hn,_,hy,hg'⟩ := (exact_rate.{0} (C.range H) τ).sharp
  obtain ⟨K⟩ := center_exists C H hg
  let F := K.lowerModel H hg
  let x := Center.pull (G:=G) (α:=α) y
  have hx : x-α • F.g x=y := by
    change x-α • K.g x=y
    rw [← K.center,sub_sub_cancel]
    exact K.right y
  obtain ⟨J⟩ := Inverse.exists_inv F C.pos C.lt
  refine ⟨F,J,x,K.back_pl H hg hp,K.lower_support (H.hl'.trans H.hp') hg,
    K.back_nn H hg hn,?_,?_⟩
  · rw [← hx,(K.relates H hg).val] at hy
    exact pos_of_mul_pos_right hy C.gap.le
  · have h1 := hg' 1
    rw [Function.iterate_one,pow_one,← hx,(K.relates H hg).step,
      (K.relates H hg).val,(K.relates H hg).undo J] at h1
    apply mul_left_cancel₀ C.gap.ne'
    rw [mul_left_comm]
    exact h1

lemma price_nn (C : Lag α) (H : Valid p ℓ) (h : ℝ) : 0 ≤ price p ℓ h α := by
  obtain ⟨F,J,x,_,_,hn,hx,hv⟩ := price_hit C H h
  have hu := J.upper (x-h • F.g x) (x-h • F.g x)
  rw [sub_self,norm_zero,zero_pow (by decide : 2≠0),zero_div,add_zero,hv] at hu
  exact nonneg_of_mul_nonneg_left ((hn _).trans hu) hx

end Relative
end PL01.Family
