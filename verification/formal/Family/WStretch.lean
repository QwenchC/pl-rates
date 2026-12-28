import Family.WCandidate
/-! Fit a certificate into the exact noiseless pattern of the scaled class. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
variable {κ : Param} {P : ℝ}

namespace Shift
variable (ha : Shift α) (H : Interior p ℓ)
include ha H

lemma scaled_b : (param (ha.inside H)).b=(param H).b := by
  rw [Param.b,Param.A,ha.scaled_a H,ha.scaled_m H,← mul_add,
    mul_div_mul_left _ _ ha.gap.ne']
  rfl

lemma scaled_angle (z v : ℝ) : angle (param (ha.inside H)) z v=angle (param H) z v := by
  rw [angle,Param.K,ha.scaled_b H]
  rfl

lemma scaled_ratio (z v : ℝ) : ratio (param (ha.inside H)) z v=ratio (param H) z v := by
  simp only [ratio,radius,ha.scaled_b H]

end Shift

namespace Card
variable {H : Interior p ℓ}

def stretch (H : Interior p ℓ) (A : Card (param H) z v P h)
    (ha : Shift α) (hd : adjusted α h-1≤1)
    (hp : P≤(1-α)*r) (he : ratio (param H) z v=r+(param H).a*((1-α)*r-P))
    (hf : z*((1-α)*r-P)=0) :
    Pattern (param (ha.inside H)) (adjusted α h-1) r := by
  let κ := param H
  let K := param (ha.inside H)
  let b := 1-α
  have hb : 0<b := ha.gap
  have ht : b*(adjusted α h-1)=h-1 := ha.right_sub
  have hP : b*(P/b)=P := mul_div_cancel₀ _ hb.ne'
  have hd' := sub_pos.mpr (ha.hgt A.moves)
  have hm : K.m=b*κ.m := ha.scaled_m H
  have hc : K.a=b*κ.a := ha.scaled_a H
  have hk : 1+K.m*(adjusted α h-1)=1+κ.m*(h-1) := by
    rw [hm,mul_comm b κ.m,mul_assoc,ht]
  have hx : b*(z*r)=z*P := by change z*(b*r-P)=0 at hf;linarith only [hf]
  have hv : ratio K z v=ratio κ z v := ha.scaled_ratio H _ _
  have hg : angle K z v=angle κ z v := ha.scaled_angle H _ _
  refine ⟨K.ha,hd'.le,hd,z,v,ratio κ z v,P/b,r-P/b,A.base,A.later,ratio_pos _ _ _,
    ratio_lt _ A.base A.later,?_,hg.trans_lt A.half,div_pos A.pos hb,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← hv];exact ratio_circle _ _ _
  · exact sub_nonneg.mpr ((div_le_iff₀ hb).mpr ((mul_comm r b).symm ▸ hp))
  · ring
  · rw [hc,mul_comm b κ.a,mul_assoc,mul_sub,hP]
    exact he
  · apply mul_left_cancel₀ hb.ne'
    rw [mul_left_comm,mul_sub,hP,mul_zero]
    exact hf
  · rw [hk,hg,hm,mul_comm b κ.m,mul_assoc κ.m,hP]
    exact A.coords.1
  · rw [hk,hg,hm,mul_comm b κ.m,mul_assoc κ.m,hx]
    exact A.coords.2
  · intro h0
    have hm0 := (mul_eq_zero.mp (hm.symm.trans h0)).resolve_left hb.ne'
    have hu := (A.convex_coords hm0).1
    rw [hc]
    apply mul_left_cancel₀ hb.ne'
    rw [mul_add,mul_add,← mul_assoc b (adjusted α h-1),ht,
      ← mul_assoc b (z*r),hx,← mul_assoc b (-(P/b)),mul_neg,hP]
    have ha0 := κ.ha
    have hz := Mpos z
    rw [show b*(-(1-ratio κ z v^2)/(2*(b*κ.a)*M z))= -(1-ratio κ z v^2)/(2*κ.a*M z)
      by field_simp]
    exact hu
  intro h0
  have hm0 := (mul_eq_zero.mp (hm.symm.trans h0)).resolve_left hb.ne'
  have hu := (A.convex_coords hm0).2
  rw [hc]
  apply mul_left_cancel₀ hb.ne'
  rw [mul_add,← mul_assoc b (P/b),hP,← mul_assoc b (z*r),hx]
  have ha0 := κ.ha
  rw [show b*(M z*(J v-J z)/(2*(b*κ.a)))=M z*(J v-J z)/(2*κ.a) by field_simp]
  exact hu
end Card
end Relative
end PL01.Family
