import Papers.ActionLineEnd
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] 
variable {p ℓ β : ℝ} {x y z : E}
variable {K L α c w a b m k σ Jx δ J M d ρ r T e g ξ j df : ℝ} {X Y P Z : E} {U : State}

namespace Line


variable (B : Model E p ℓ β)
lemma append (hr : 0<r) (hl : 0<ℓ+r) (hw : w=r+p) (hk : K*r=w) :
    ∃ z∈B.D, K*B.F z+w/2*‖z-B.jump‖^2≤B.F B.jump := by
  obtain ⟨z,hz,he⟩ := B.data.envelope hr hl B.move.1
  refine ⟨z-B.orig,show B.orig+(z-B.orig)∈B.obj.D from by rw [add_sub_cancel];exact hz,?_⟩
  rw [B.at_jump,Model.F,add_sub_cancel,Model.jump,sub_sub_sub_cancel_right]
  rw [Split.sqdist,← hw] at he
  apply le_of_mul_le_mul_left _ hr
  linear_combination he+B.obj.F z*hk

namespace Terminal
variable (A : Terminal ℓ β L w m k σ M Jx U)
include A

lemma result (hr : 0<r) (hl : 0<ℓ+r) (hw : w=r+p) (hk : K*r=w)
    (hi : K+p*(U.I+σ)=L^2)
    (h : ∀ z∈B.D,B.value U B.X (debt B.sec B.jump) (debit (1-β) (β-ℓ) m k B.X B.Y) z
      ≤K*(B.F z-B.F 0)) :
    L^2*B.F 0≤B.F B.jump := by
  obtain ⟨z,hz,hf⟩ := append B hr hl hw hk
  have t := mul_le_mul_of_nonneg_left B.pl0 (div_nonneg A.sn zero_le_two)
  rw [← hi]
  linarith only [h z hz,hf,t,A.bound B z]
end Terminal
end Line
end PL01.Family.PG.Action
