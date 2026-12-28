import Papers.SeedPlan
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
structure Balanced (q : Plan) (G : ℝ) : Prop where
  aa : q.a^2=1/2
  u : q.u^2+q.t*q.dm*q.u=1/2-G*q.t^2
  v : q.v^2=1+q.t*q.u-G*q.t^2
  h : q.h*(1-q.t*q.a)=2*q.u*q.v+q.t*(q.u*(1-q.dm)-q.a*q.dm)-2*G*q.t^2
  r : q.r=2*q.a*q.u-q.t*q.a*(q.h-q.dm)
  b : q.b=1+2*q.a*q.v

namespace Plan
variable (q : Plan)
def ap := -2*q.M*q.u+q.μ*q.d+q.w*q.bf*q.s-q.t*q.u
def bp := -2*q.M*q.v+q.μ-q.w*q.bf*q.s+q.t*(q.u+q.a)
def cp := q.bf*q.π'-2*q.M*q.a-q.t*q.a
def ah := -2*q.β*q.u-q.t*q.L*q.u+q.β*(1-q.π')*q.bf*q.s
def bh := -2*q.β*q.v+q.t*q.L*(q.u+q.a)-q.β*(1-q.π')*q.bf*q.s
def ch := q.bf*q.β-2*q.β*q.a-q.t*q.L*q.a
def ph := 2*q.M*q.β+q.β*(1-q.π')*q.bf^2
def hh := q.β^2+q.β*(1-q.β)/2*q.bf^2
def pp := q.μ-q.M^2-q.w/2*q.bf^2
def pureTerm (G : ℝ) := G*q.t^2-q.w/2*q.s^2
def residual (G : ℝ) (A B C P H : E) (e : ℝ) :=
  q.pureTerm G*‖A-B‖^2+q.pp*‖P‖^2+q.γ*e+
  (q.ap*⟪A,P⟫+q.bp*⟪B,P⟫+q.cp*⟪C,P⟫)+
  (q.ah*⟪A,H⟫+q.bh*⟪B,H⟫+q.ch*⟪C,H⟫)-q.ph*⟪P,H⟫-q.hh*‖H‖^2
end Plan

set_option maxHeartbeats 1700000 in
lemma Balanced.exact {G : ℝ} (z : Balanced q G) (A B C P H : E) (l j e : ℝ) :
    q.price A B C P H l j =
    q.t*q.dues A B C P H l j e+‖q.Z A B C P H‖^2+
      q.μ*(l-e-⟪P,B+q.d • A+P⟫)+(1-q.t*q.a)*j+q.residual G A B C P H e := by
  simp only [Plan.price,Plan.dues,Plan.Z,Plan.variance,Plan.diff,
    Plan.residual,Plan.pureTerm,Plan.γ,Plan.ap,Plan.bp,Plan.cp,Plan.ah,Plan.bh,
    Plan.ch,Plan.ph,Plan.hh,Plan.pp,Plan.μ,←real_inner_self_eq_norm_sq,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm A B,
    real_inner_comm A C,
    real_inner_comm A P,
    real_inner_comm A H,
    real_inner_comm B C,
    real_inner_comm B P,
    real_inner_comm B H,
    real_inner_comm C P,
    real_inner_comm C H,
    real_inner_comm P H]
  linear_combination -⟪C,C⟫*z.aa - ⟪A,A⟫*z.u - ⟪B,B⟫*z.v + ⟪A,B⟫*z.h +
    ⟪A,C⟫*z.r + ⟪B,C⟫*z.b

end Coin.Seeds
end PL01.Family
