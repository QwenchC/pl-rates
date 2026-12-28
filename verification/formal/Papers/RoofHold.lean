import Papers.RoofAdd
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

lemma tangent_line (hk : 0 < κ) (hz : (req κ y-z)^2 ≤ 2*κ*h) :
    threshold κ y+y*(y-z) ≤ h := by
  apply le_of_mul_le_mul_left _ hk
  unfold threshold
  unfold req at hz
  linarith only [hz,sq_nonneg (z-y)]

lemma Chamber.touched (C : Chamber E ξ R) (hu : u ∈ C.points)
    (h : Touch C.points u (x-u.1)) :
    C.opt x=u ∧ C.fn.f x=u.2+‖x-u.1‖^2/2 := by
  have ht := C.model.hit x hu (touch_support.mp h)
  have hf : C.fn.f x=u.2+‖x-u.1‖^2/2 := by
    change C.model.value x=_
    rw [ht.2,show C.model.m=0 by rfl]
    simp [cost,energy]
  refine ⟨?_,hf⟩
  have he : (C.opt x).1=u.1 := sub_right_inj.mp (show x-(C.opt x).1=x-u.1 from ht.1)
  rw [C.val,he] at hf
  exact Prod.ext he (add_right_cancel hf)


namespace Next
variable {C : Chamber E ξ R} {D : Chamber E c R}
variable (H : Next C D e κ y)
include H

lemma same (hz : (req κ y-⟪e,(C.opt x).1⟫)^2 ≤ 2*κ*(C.opt x).2) :
    response D.fn x=response C.fn x ∧ D.opt x=C.opt x := by
  have hu := (H.iff _).mpr ⟨C.mem x,hz⟩
  have ht : Touch D.points (C.opt x) (x-(C.opt x).1) := by
    intro w hw
    exact C.support x _ ((H.iff _).mp hw).1
  have he := (D.touched hu ht).1
  refine ⟨?_,he⟩
  simp only [response,D.grad,C.grad,D.val,C.val,he]

lemma origin (hY : C.Y=0) (hy : 0<y) (hf : y ≤ R) (hh : threshold κ y ≤ 1) :
    D.fn.f 0=floorVal κ y ∧ (D.opt 0).2=threshold κ y := by
  have hk := H.pos
  have h0 : (0,0) ∈ C.S := hY ▸ C.cell.tip
  have hu : (y • e,threshold κ y) ∈ D.points := by
    apply (H.iff _).mpr
    refine ⟨⟨?_,?_⟩,?_⟩
    · change (C.P.starProjection (y • e),threshold κ y) ∈ C.S
      rw [map_smul,proj_zero H.perp,smul_zero]
      exact C.cell.raise (0,0) h0 _ (by change 0 ≤ threshold κ y;unfold threshold;positivity) hh
    · simpa [norm_smul,H.unit,abs_of_pos hy] using hf
    simp only [real_inner_smul_right,real_inner_self_eq_norm_sq,H.unit,threshold,req]
    apply le_of_eq;ring
  have ht : Touch D.points (y • e,threshold κ y) (0-y • e) := by
    apply touch_iff.mpr
    intro w hw
    have hl := tangent_line hk ((H.iff _).mp hw).2
    simp only [zero_sub,inner_neg_left,real_inner_smul_left,inner_sub_right,
      real_inner_self_eq_norm_sq,H.unit,norm_smul,Real.norm_eq_abs,abs_of_pos hy]
    linarith only [hl]
  obtain ⟨he,hl⟩ := D.touched (x:=0) hu ht
  refine ⟨?_,by rw [he]⟩
  rw [hl]
  simp [threshold,norm_smul,H.unit,floorVal]
  ring

end Next

end PL01.Family.Oracle.Ill.Roof
