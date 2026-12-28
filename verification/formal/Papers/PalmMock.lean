import Papers.PalmNormal
import Papers.PalmBound
import Papers.ShieldAngle
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}
def Narrow (f : Haven E q ε ξ ω R) (ν : ℝ) (V : E) : Prop :=
  Tiny ν f.B V ∧ Tiny ν f.C V ∧ Tiny ν f.D V

namespace Haven
variable (f : Haven E q ε ξ ω R)

variable {ν : ℝ}

lemma ortho (X : E) : ⟪f.A,across f.A X⟫=0 := across_orth (f.axes.aa.trans_ne f.h.x.ne') X

lemma lateral (v₀ : Tolerance ξ R ν) (h : Tiny ν f.A X) :
    ‖X‖ ≤ 2*‖across f.A X‖ := by
  have hh : |along f.A X| ≤ ‖X‖/6 := by
    rw [along,f.axes.aa,abs_div,abs_of_pos f.h.x]
    have hv : ν ≤ 1 := by linarith only [v₀.small]
    apply div_le_div₀ (norm_nonneg _) _ (by norm_num) f.law.x.1
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hv)
  have hk := norm_add_le (along f.A X • f.A) (across f.A X)
  rw [←split_axis,norm_smul,Real.norm_eq_abs] at hk
  linarith only [hk,mul_le_mul hh f.A3 (norm_nonneg _) (by positivity)]

lemma tiny_scaled (v₀ : Tolerance ξ R ν)
    (ht : Tiny ν f.A X) (h : Narrow f ν X) :
    f.Small (clamp f.A X R • across f.A X) ∧
      clamp f.A X R*max (along f.A X) 0*q.x ≤ ξ := by
  let c := clamp f.A X R
  have hc : 0 < c := (ratio_mem f.room.pos _).1
  have hn := f.lateral v₀ ht
  have hw := (across_le (f.axes.aa.trans_ne f.h.x.ne') X)
  have hb : c*‖across f.A X‖ ≤ R :=
    (mul_le_mul_of_nonneg_left hw hc.le).trans (ratio_upper f.room.pos _)
  have he : 2*ν*(c*‖across f.A X‖) ≤ ξ := by
    linarith only [mul_le_mul_of_nonneg_left hb v₀.pos.le,v₀.width,v₀.pos]
  refine ⟨⟨?_,(h.1.drop f.axes.ba hn v₀.pos.le).shift hc.le he,
    (h.2.1.drop f.axes.ca hn v₀.pos.le).shift hc.le he,
    (h.2.2.drop f.da hn v₀.pos.le).shift hc.le he⟩,?_⟩
  · rw [real_inner_smul_right,f.ortho,mul_zero]
  have hd : max (along f.A X) 0*q.x ≤ 2*ν*‖across f.A X‖ := by
    rw [max_mul_of_nonneg _ _ f.h.x.le,zero_mul,along,f.axes.aa,div_mul_cancel₀ _ f.h.x.ne']
    apply max_le _ (mul_nonneg (by have := v₀.pos;positivity) (norm_nonneg _))
    have hv := (abs_le.mp ht).2
    linarith only [hv,mul_le_mul_of_nonneg_left hn v₀.pos.le]
  change c*max (along f.A X) 0*q.x ≤ ξ
  linarith only [he,mul_le_mul_of_nonneg_left hd hc.le]

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family
