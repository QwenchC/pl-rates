import Papers.NoisyAngles
import Family.Selection
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)

def c := r*O.σ/(d+e*r)
def chordRatio := d*O.σ/(r+e*d)
def B := κ'.A*(1+O.C.z^2)*(1+O.C.z/O.C.v)
def costB := κ.A*(1+O.C.z^2)*(1+O.C.z/O.C.v)
def Xi := Choice.score κ.m κ.n O.c O.C.z O.costB
def front := O.σ-e*O.C.z-O.c*(e+O.σ*O.C.z)

include O
lemma end_param : O.C.v=root κ' O.C.z := by
  have hv : O.C.P=ratio κ' O.C.z O.C.v := by
    rw [O.proj,← Direct.radius_eq O.C,O.last]
  exact ((Direct.as_card O.C O.hd).before_or_at hv.le).2 hv
lemma rate : r=rho κ' O.C.z := by
  exact O.last.symm.trans ((Direct.radius_eq O.C).trans (by rw [O.end_param,rho]))
lemma duration : d=critical κ' O.C.z := by
  have he := (Direct.as_card O.C O.hd).span
  rw [O.proj.trans O.rate,O.end_param] at he
  exact add_left_cancel (he.trans (Direct.endpoint κ' O.C.base).span.symm)
lemma gap : d<r := O.duration.trans_lt ((crit_gap_high κ' O.C.base).trans_eq O.rate.symm)
lemma α_pos : 0<d+e*r := add_pos_of_pos_of_nonneg O.hd (mul_nonneg O.he O.C.rpos.le)
lemma β_pos : 0<r+e*d := add_pos_of_pos_of_nonneg O.C.rpos (mul_nonneg O.he O.hd.le)
lemma cpos : 0<O.c := div_pos (mul_pos O.C.rpos O.spos) O.α_pos
lemma u_pos : 0<O.chordRatio := div_pos (mul_pos O.hd O.spos) O.β_pos
lemma side : 0<1+e := add_pos_of_pos_of_nonneg zero_lt_one O.he
lemma order : O.chordRatio<O.σ/(1+e) ∧ O.σ/(1+e)<O.c := by
  rw [chordRatio,c,div_lt_div_iff₀ O.β_pos O.side,div_lt_div_iff₀ O.side O.α_pos]
  constructor <;> linarith only [mul_lt_mul_of_pos_right O.gap O.spos]
lemma wide : O.chordRatio<O.c := O.order.1.trans O.order.2
lemma front_lt : O.front < O.c-O.C.z := by
  have ht := (div_lt_iff₀ O.side).mp O.order.2
  have hj : 1-e<O.c*O.σ := by
    apply lt_of_mul_lt_mul_right _ O.side.le
    linarith only [O.sumsq,mul_lt_mul_of_pos_right ht O.spos]
  unfold front
  linarith only [mul_lt_mul_of_pos_right hj O.hz,ht]
lemma B_cost : O.B=b*O.costB := by
  rw [B,costB,Param.A,Param.A,O.L.m,O.L.a];ring
lemma B_pos : 0<O.B := by
  have h1 := O.hz
  have h2 := h1.trans O.C.later
  have ha := κ'.Apos
  unfold B
  positivity
lemma cost_pos : 0<O.costB := pos_of_mul_pos_right (O.B_cost ▸ O.B_pos : 0<b*O.costB) O.L.pos.le

lemma restore_c : O.c = (r-h*e)*O.σ/(h-1+e*(r-h*e)) := by
  have he : r-h*e=b*r := by linarith only [O.pay]
  have hd : h-1=b*d := by linarith only [O.step]
  rw [he,hd,mul_left_comm e,← mul_add,mul_assoc,mul_div_mul_left _ _ O.L.pos.ne'];rfl

lemma Xi_formula : O.Xi=κ.m*(((r-h*e)*O.σ/(h-1+e*(r-h*e)))^2/κ.n+
    ((r-h*e)*O.σ/(h-1+e*(r-h*e))-O.C.z)^2/
      (κ.A*(1+O.C.z^2)*(1+O.C.z/O.C.v))) := by rw [← O.restore_c];rfl

end Orbit

end Relative.ScalePath
end PL01.Family
