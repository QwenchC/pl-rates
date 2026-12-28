import Papers.SeedDeviations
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

def outputs (q : Plan) (A B P H : E) (f : E → ℝ) :=
  q.mean (f (q.left A B)) (f (q.right A (B+P))) (f (q.right A (B+(P+H))))
def raw (q : Plan) (F : Smooth E) (A B P H : E) := outputs q A B P H F.f
def finalFees (q : Plan) (F : Smooth E) (A B P H : E) :=
  outputs q A B P H (fee F (q.siteB A))
def probeFee (q : Plan) (F : Smooth E) (A : E) := fee F 0 (q.siteB A)
def extra (q : Plan) (F : Smooth E) (A : E) := fee F (q.siteT A) (q.siteB A)

lemma fee_cost (ha : negGrad F 0=A) (hb : negGrad F (q.siteB A)=B)
    {x Y : E} (hy : negGrad F x=Y) :
    F.f 0-F.f x=⟪A,A⟫/2+⟪B,B⟫+q.h*⟪A,B⟫+probeFee q F A+
      fee F (q.siteB A) x+charge Y (x-(q.siteB A+B)) := by
  simp only [probeFee,fee,credit,charge,ha,hb,hy]
  simp only [Plan.siteB,zero_add,inner_add_right,
    inner_sub_right,real_inner_smul_right,real_inner_comm A B]
  ring

namespace Run
variable (r : Run q F A B P H U V X)
include r
lemma cost (g : Good q) :
    q.price A B (q.mix U V X) P H (probeFee q F A) (finalFees q F A B P H) ≤
      F.f 0-raw q F A B P H := by
  apply (price_le g _ _ _ _ _ _ _ _ _).trans
  have h₀ := fee_cost r.a r.b r.u
  have h₁ := fee_cost r.a r.b r.v
  have h₂ := fee_cost r.a r.b r.x
  rw [←Y₀] at h₀
  rw [←Y₁] at h₁ h₂
  simp only [finalFees,raw,outputs,Plan.mean]
  apply le_of_eq
  linear_combination -(1-q.π')*h₀ - (q.π'-q.β)*h₁ - q.β*h₂

lemma middle :
    probeFee q F A-extra q F A-⟪P,B+q.d • A+P⟫=fee F 0 (q.siteT A) := by
  simp only [probeFee,extra,fee,r.a,r.b,r.t]
  simp only [Plan.siteT,zero_add,inner_add_left,
    inner_add_right,inner_sub_right,real_inner_smul_right]
  ring
end Run

lemma finalFees_nn (g : Good q) (m : Model q.D F) : 0 ≤ finalFees q F A B P H := by
  unfold finalFees outputs
  have h : q.mean 0 0 0=0 := by simp [Plan.mean]
  exact h.ge.trans (g.mean_le (m.fees g.hp _ _) (m.fees g.hp _ _) (m.fees g.hp _ _))

end Coin.Seeds
end PL01.Family
