import Papers.OneValue
/-! Paper V §8. Retaining the positive square in the inverse-envelope inequality. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative.OneQuery
open Module
variable {p ℓ e h α R r τ m b t : ℝ} {F : Smooth E} {x y g v u w z : E}


lemma inverse_remainder (I : Inverse F α) (u x : E) :
    2*α*F.f x+(1-α)*‖x-I.P u‖^2 ≤ 2*α*I.f u+‖x-u‖^2 := by
  let v := x-I.P u
  have h := (abs_le.mp (F.quadratic (I.P u) v)).2
  rw [show I.P u+v=x by unfold v; abel] at h
  have h' : x-u = v+α • I.g u := by rw [← I.center]; unfold v; abel
  change F.f x - F.f (I.P u)-⟪I.g u,v⟫ ≤ _ at h
  rw [h',norm_add_sq_real,real_inner_smul_right,real_inner_comm (I.g u) v,
    norm_smul,Real.norm_eq_abs,abs_of_pos I.pos]
  unfold Inverse.f
  have ha := I.pos
  unfold v at h ⊢
  linear_combination 2*α*h

def bracket (α R : ℝ) (w z : E) := R^2-‖w‖^2+(1-α)*‖w-z‖^2
def ideal (h : ℝ) (g w : E) := -(h • (g+w))

theorem residual (H : Valid p ℓ) (B : Lag α) (hh : 0<h) (he : 0 ≤ e)
    (hs : weighted p ℓ h α=(h*e)^2)
    (A : Admissible F p ℓ) (h0 : F.f 0=1) :
    ∃ z : E, ∀ w : E, F.f (ideal h (F.g 0) w)+
      h^2/(2*α)*bracket α (e*‖F.g 0‖) w z ≤ factorSq p ℓ h e := by
  obtain ⟨I⟩ := Inverse.exists_inv F B.pos B.lt
  let c := (0:E)-h • F.g 0
  let z := h⁻¹ • (c-I.P c)
  have ha := B.pos
  refine ⟨z,?_⟩
  intro w
  have hw : ideal h (F.g 0) w-I.P c= -(h • (w-z)) := by
    have he : h • z=c-I.P c := smul_inv_smul₀ hh.ne' _
    rw [ideal,smul_add,smul_sub,he]
    unfold c;abel
  have hu : ideal h (F.g 0) w-c= -(h • w) := by
    unfold ideal c;rw [smul_add];abel
  have hi := inverse_remainder I c (ideal h (F.g 0) w)
  rw [hw,hu,norm_neg,norm_neg,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at hi
  have hp : I.f c ≤ price p ℓ h α*(1-α/2*‖F.g 0‖^2) := by
    simpa only [budget,h0] using price_bound B H I A.pl A.lower A.nn 0 h
  have he : factorSq p ℓ h e=price p ℓ h α := by
    exact (show Shift α from ⟨ha.le,B.lt⟩).solves H he hs
  rw [he,bracket]
  unfold weighted at hs
  apply le_of_mul_le_mul_left _ (show 0<2*α by positivity)
  rw [mul_add,← mul_assoc (2*α) (h^2/(2*α)),mul_div_cancel₀ _ (by positivity)]
  linear_combination hi+2*α*hp-‖F.g 0‖^2*hs

end Relative.OneQuery
end PL01.Family
