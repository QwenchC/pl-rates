import Papers.AngularFit
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Return
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {F G : Smooth E} {x y : E} {c : ℝ} {V : ℕ → E} {R : E → E}

structure Back (α : ℝ) (F G : Smooth E) (R : E → E) : Prop where
  pay : ∀ x,R x-α • F.g (R x)=x
  grad : ∀ x,G.g x=(1-α) • F.g (R x)
  cost : ∀ x,G.f x=(1-α)*(F.f (R x)-α/2*‖F.g (R x)‖^2)
  onto : Function.Surjective R

lemma lift_model (H : Valid p ℓ) (ha : Shift α)
    (U : Admissible G (tilt α p) (tilt α ℓ)) :
    ∃ (F : Smooth E) (R : E → E), Admissible F p ℓ ∧ Back α F G R := by
  rcases ha.nn.eq_or_lt with hz|hz
  · refine ⟨G,id,by simpa [← hz,tilt] using U,?_⟩
    exact ⟨by simp [← hz],by simp [← hz],by simp [← hz],Function.surjective_id⟩
  have A : Lag α := ⟨hz,ha.lt⟩
  obtain ⟨K⟩ := center_exists A H U.lower
  let F := K.lowerModel H U.lower
  let R := Center.pull (G:=G) (α:=α)
  have hx (u : E) : R u-α • F.g (R u)=u := by
    change R u-α • K.g (R u)=u
    rw [← K.center,sub_sub_cancel]
    exact K.right _
  refine ⟨F,R,⟨K.back_pl H U.lower U.pl,K.lower_support (H.hl'.trans H.hp') U.lower,
    K.back_nn H U.lower U.nn,?_⟩,hx,?_,?_,?_⟩
  · obtain ⟨o,ho⟩ := U.attains
    refine ⟨R o,?_⟩
    change K.f (Center.pull o)=0
    rw [Center.f,Center.g,K.right,ho,grad_zero G U.nn ho];simp
  · intro u
    rw [← (K.relates H U.lower).vec]
    change G.g u=G.g (R u-α • F.g (R u))
    rw [hx]
  · intro u
    change G.f u=(1-α)*((K.lowerModel H U.lower).f (R u)-α/2*‖(K.lowerModel H U.lower).g (R u)‖^2)
    rw [← (K.relates H U.lower).val]
    exact congrArg G.f (hx u).symm
  intro x
  refine ⟨K.P x,?_⟩
  change K.P x+α • K.g x=x
  rw [← K.center];abel

structure Path (F : Smooth E) (h α r c : ℝ) (V : ℕ → E) : Prop where
  start : 0<F.f (V 0)
  update : ∀ i,V (i+1)=V i-h • F.g (V i)+α • F.g (V (i+1))
  value : ∀ i,F.f (V (i+1))=r^2*F.f (V i)
  lengths : ∀ i,‖F.g (V (i+1))‖=r*‖F.g (V i)‖
  angle : ∀ i,⟪F.g (V (i+1)),F.g (V i)⟫=r*c*‖F.g (V i)‖^2

end Relative.Return
end PL01.Family
