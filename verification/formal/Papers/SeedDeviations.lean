import Papers.SeedVariance
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Seeds
open Oracle
variable {q : Plan} {F : Smooth E} {A B P H C U V X : E}

omit [CompleteSpace E]

def spread (q : Plan) (x y z : E) :=
  (q.mean ⟪x,x⟫ ⟪y,y⟫ ⟪z,z⟫-⟪q.mix x y z,q.mix x y z⟫)/2
set_option maxHeartbeats 800000 in
lemma spread_explicit (q : Plan) (x y z : E) :
    spread q x y z=q.w/2*‖y-x‖^2+q.β*(1-q.π')*⟪y-x,z-y⟫+
    q.β*(1-q.β)/2*‖z-y‖^2 := by
  simp only [spread,Plan.mean,Plan.mix,Plan.w,←real_inner_self_eq_norm_sq,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm x y,
    real_inner_comm x z,
    real_inner_comm y z]
  ring

def Y₀ (q : Plan) (A B : E) := q.left A B-(q.siteB A+B)
def Y₁ (q : Plan) (A B P : E) := q.right A (B+P)-(q.siteB A+B)
lemma spread_run (q : Plan) (A B P H : E) :
    spread q (Y₀ q A B) (Y₁ q A B P) (Y₁ q A B (P+H))=q.variance A B P H := by
  have h : Y₁ q A B P-Y₀ q A B=q.diff A B P := by
    unfold Y₀ Y₁ Plan.diff Plan.left Plan.right Plan.c₀ Plan.c₁ Plan.b₀ Plan.bf
    module
  have i : Y₁ q A B (P+H)-Y₁ q A B P=q.bf • H := by
    unfold Y₁ Plan.right
    module
  rw [spread_explicit,h,i,Plan.variance,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs]
  ring
lemma mean_run (q : Plan) (A B P H : E) :
    q.mix (Y₀ q A B) (Y₁ q A B P) (Y₁ q A B (P+H))=
    q.r • A+(q.b-1) • B+q.bf • (q.π' • P+q.β • H) := by
  unfold Y₀ Y₁ Plan.mix Plan.left Plan.right Plan.c₀ Plan.c₁ Plan.b₀ Plan.bf Plan.siteB
  module

lemma price_le (g : Good q) (A B P H U V X : E) (l j : ℝ) :
    q.price A B (q.mix U V X) P H l j ≤ ⟪A,A⟫/2+⟪B,B⟫+q.h*⟪A,B⟫+l+j+
      q.mean (charge U (Y₀ q A B)) (charge V (Y₁ q A B P)) (charge X (Y₁ q A B (P+H))) := by
  have h := charge_mean g (Y₀ q A B) (Y₁ q A B P) (Y₁ q A B (P+H)) U V X
  rw [←spread,spread_run,mean_run,charge,inner_add_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm A (q.mix U V X),real_inner_comm B (q.mix U V X)] at h
  unfold Plan.price
  linarith only [h]

end Coin.Seeds
end PL01.Family
