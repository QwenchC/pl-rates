import Papers.SeedTest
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

def localD (q : Plan) (A B C P : E) (d l j e : ℝ) :=
  q.u*(-l+⟪A-B,B+d • A+P⟫)+q.a*(j+⟪B-C,(q.h-d) • A-P⟫)+q.ω*e
def tests (q : Plan) (F : Smooth E) (A B P H : E) :=
  q.rest (bill q F A B P H (q.siteT A)) (bill q F A B P H (q.siteR A))

namespace Run
variable (r : Run q F A B P H U V X)
include r

set_option maxHeartbeats 1200000 in
lemma bill_at {Y R : E} {d : ℝ} (hy : Y=(1+d) • A) (hr : negGrad F Y=B+R) :
    bill q F A B P H Y =
      localD q A B (q.mix U V X) R d (probeFee q F A) (finalFees q F A B P H)
        (fee F Y (q.siteB A))+(q.M-q.β)*fee F Y (q.siteT A)+q.β*fee F Y (q.siteR A) := by
  unfold bill
  apply congrArg (·+q.β*fee F Y (q.siteR A))
  apply congrArg (·+(q.M-q.β)*fee F Y (q.siteT A))
  simp only [localD,probeFee,finalFees,outputs,fee,hr,r.a,r.b,r.u,r.v,r.x]
  simp only [Plan.ω,Plan.sigma,Plan.mix,Plan.mean,hy,Plan.siteB,zero_add,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

lemma bill_mix (g : Good q) :
    tests q F A B P H =
    q.dues A B (q.mix U V X) P H (probeFee q F A) (finalFees q F A B P H) (extra q F A)+
    q.L*q.ω*(fee F (q.siteR A) (q.siteB A)-extra q F A)+
    (1-q.L)*q.β*fee F (q.siteT A) (q.siteR A)+q.L*(q.M-q.β)*fee F (q.siteR A) (q.siteT A) := by
  rw [tests,r.bill_at (show q.siteT A=(1+q.d) • A from rfl) r.t,
    r.bill_at (show q.siteR A=(1+q.a) • A from rfl) r.r,fee_self,fee_self]
  simp only [extra,Plan.dues,localD,Plan.rest,g.dm,inner_add_right,
    inner_sub_right,real_inner_smul_right]
  ring
end Run

end Coin.Seeds
end PL01.Family
