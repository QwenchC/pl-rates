import Family.RPlan
/-! The sum of squares for a 3 to 1 lottery, including the self-support correction. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Coin

open Interp Oracle


omit [CompleteSpace E]

def mix (C₀ C₁ : E) := (3/4:ℝ) • C₀+(1/4:ℝ) • C₁

def Params.Z (q : Params) (a : ℝ) (A B C P : E) :=
  q.u • A+q.v • B+a • C+q.θ • P

def Params.D (q : Params) (a : ℝ) (A B C P : E) (l k e : ℝ) :=
  q.u*(-l+⟪A-B,B+q.d • A+P⟫)+a*(k+⟪B-C,(q.h-q.d) • A-P⟫)+(q.mass a-q.θ)*e

def Params.J (q : Params) (A B C P : E) (l k : ℝ) :=
  ⟪A,A⟫/2+⟪B,B⟫+q.h*⟪A,B⟫+l+k+⟪C,C⟫/2+q.r*⟪A,C⟫+
    (q.b-1)*⟪B,C⟫+q.b/4*⟪C,P⟫-3/32*q.b^2*⟪P,P⟫

variable {q : Params} {a t l k e : ℝ} {A B C P : E}

set_option maxHeartbeats 800000 in
theorem Prices.balance (w : Prices q a t) (A B C P : E) (l k e : ℝ) :
    q.J A B C P l k =
      t*q.D a A B C P l k e + ⟪q.Z a A B C P,q.Z a A B C P⟫ +
      q.μ*(l-e-⟪P,B+q.d • A+P⟫)+(1+t*q.u-q.μ)*l+(1-t*a)*k+
      (q.μ-t*(q.mass a-q.θ))*e+(q.μ-q.θ^2-3/32*q.b^2)*⟪P,P⟫+
      (1/2-q.u^2-t*q.u*q.d)*⟪A,A⟫+(1-q.v^2+t*q.u)*⟪B,B⟫ := by
  simp only [Params.J,Params.D,Params.Z,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,real_inner_smul_right,real_inner_smul_left,real_inner_comm A B,
    real_inner_comm A C,real_inner_comm A P,real_inner_comm B C,
    real_inner_comm B P,real_inner_comm C P]
  linear_combination -⟪C,C⟫*w.cc - ⟪A,B⟫*w.ab - ⟪A,C⟫*w.ac - ⟪B,C⟫*w.bc -
    ⟪A,P⟫*w.ap - ⟪B,P⟫*w.bp - ⟪C,P⟫*w.cp

theorem Prices.bound (w : Prices q a t) (hl : 0 ≤ l) (hk : 0 ≤ k) (he : 0 ≤ e)
    (hp : 0 ≤ l-e-⟪P,B+q.d • A+P⟫) (C : E) :
    t*q.D a A B C P l k e+‖q.Z a A B C P‖^2+t^2*‖A‖^2 ≤ q.J A B C P l k := by
  rw [w.balance A B C P l k e,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq P,
    real_inner_self_eq_norm_sq A,real_inner_self_eq_norm_sq B]
  have hu := mul_le_mul_of_nonneg_right w.aa (sq_nonneg ‖A‖)
  have hv := mul_le_mul_of_nonneg_right w.bb (sq_nonneg ‖B‖)
  linarith only [hu,hv,mul_nonneg w.posμ hp,mul_nonneg w.l hl,mul_nonneg w.l' hk,
    mul_nonneg w.e he,mul_nonneg w.pp (sq_nonneg ‖P‖)]

def Params.edge (q : Params) (A B C R : E) :=
  ⟪C,C⟫/2 + ⟪C,q.r • A+q.b • R-B⟫

set_option maxHeartbeats 600000 in
theorem variance (q : Params) (A B C₀ C₁ P : E) (l k : ℝ) :
    ⟪A,A⟫/2+⟪B,B⟫+q.h*⟪A,B⟫+l+k+
      (3*q.edge A B C₀ B+q.edge A B C₁ (B+P))/4 =
    q.J A B (mix C₀ C₁) P l k+3/32*‖C₁-C₀+q.b • P‖^2 := by
  rw [←real_inner_self_eq_norm_sq]
  simp only [Params.J,Params.edge,mix,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,real_inner_smul_right,real_inner_smul_left,real_inner_comm A C₀,
    real_inner_comm B C₀,real_inner_comm A C₁,real_inner_comm B C₁,
    real_inner_comm C₀ C₁,real_inner_comm C₀ P,real_inner_comm C₁ P]
  ring
