import Papers.MyrtlePrice
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {P : Sample Y} {s t u v : ℝ}
namespace Sample.Proper
variable (H : Y.Good) (M : P.Proper)
include M

include H
lemma f₀ (s : ℝ) : P.f₀ s=pointFee P.node.x Y.alpha P.node.k s := by
  have hl := M.length_pos s
  have ha := H.alpha
  rw [Sample.f₀,Raw.alpha_eq,compressed_sag one_pos (by positivity),L,pointFee,
    Pattern.f₀,Pattern.gap,mul_div_assoc]
  rfl
lemma merit (off : Bool) (s : ℝ) : P.merit s=P.node.margin (Y.row off) s := by
  rw [Sample.merit,M.free H off,M.f₀ H,Raw.a_eq];rfl
lemma compare (off : Bool) (hc : 0<P.lifted s) :
    P.compare s=P.node.comparison (Y.row off) s := by
  have ha := H.alpha
  simp only [Sample.compare,Raw.alpha_eq,M.free H off,Raw.a_eq]
  rw [compressed_sag one_pos (by positivity : 0<1+1*1*P.lifted s*Y.alpha)]
  rw [Sample.lifted,Raw.alpha_eq,L,Node.comparison,Pattern.f₀,Pattern.gap]
  change P.node.free (Y.row off)-(1-P.node.x)*sag 1 (Y.alpha+cornerLength P.node.k s-Y.k) Y.alpha/
      ((Y.alpha+cornerLength P.node.k s-Y.k)*Y.e^2)=
    P.node.free (Y.row off)-(1-P.node.x)*(sag 1 (Y.alpha+cornerLength P.node.k s-Y.k) Y.alpha/
      (Y.alpha+cornerLength P.node.k s-Y.k))/Y.e^2
  rw [div_mul_eq_div_div,mul_div_assoc]
lemma f₂ (ht : 0<P.turn s) : P.f₂ s=westFee Y.z Y.alpha P.node.k s := by
  have hl := M.length_pos s
  have ha := H.alpha
  rw [Sample.f₂,Raw.alpha_eq,compressed_sag (wt P) ht,
    compressed_sag one_pos (by positivity),Raw.pair_eq one_pos,L,W,westFee,Pattern.f₂,Pattern.gap]
  ring
lemma balance (off : Bool) (ht : 0<P.turn s) : P.balance s=P.node.balance (Y.row off) s := by
  rw [Sample.balance,Raw.R_eq,Raw.q_eq H,M.f₂ H ht,← mul_div_assoc,mul_one]
  rfl
end Sample.Proper

end PL01.Family.TwoQuery.Slate.Motion
