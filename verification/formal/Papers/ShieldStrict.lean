import Papers.ShieldPolicy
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

variable {M : Kit}
lemma strict (s : M.Safe) : M.w.τ+M.w.η^3*((M.H/M.w.x-M.b/M.w.m)+
    (M.H^2/M.w.x+M.b^2/M.w.m)/(2*M.lo*(M.H/M.w.x-M.b/M.w.m))) < M.dur := by
  rw [s.d0,s.q0]
  have he:=s.η
  have hp : (M.w.c+M.w.η^2*M.T)^2<2*M.D := by
    linarith only [s.identity,mul_pos s.η s.speed]
  have hi : M.w.c+M.w.η^2*M.T < √(2*M.D) := by
    have hd := s.D
    nlinarith only [sq_sqrt (by positivity : 0 ≤ 2*M.D),sqrt_nonneg (2*M.D),hp]
  have hd : M.w.η^2*M.Q/(2*M.lo*(M.w.η*M.D))=M.w.η*(M.Q/(2*M.lo*M.D)) := by
    field_simp [s.η.ne',s.D.ne',s.lo.ne']
  rw [hd,Warp.τ,Kit.dur]
  rw [Kit.T] at hi
  linarith only [mul_lt_mul_of_pos_left hi (sq_pos_of_pos he)]

theorem stronger (s : M.Safe) :
    ∃ ω d τ : ℝ, 0 < ω ∧ Wave (M.w.η^3) d M.lo τ
      (M.H/M.w.x-M.b/M.w.m) (M.H^2/M.w.x+M.b^2/M.w.m) M.H ∧
      2/M.w.x+1/M.w.m+ω^2 ≤ 1/2+τ := by
  have H := strict s
  let g := M.dur-(M.w.τ+M.w.η^3*((M.H/M.w.x-M.b/M.w.m)+
    (M.H^2/M.w.x+M.b^2/M.w.m)/(2*M.lo*(M.H/M.w.x-M.b/M.w.m))))
  have he : 0<g := sub_pos.mpr H
  refine ⟨√g,M.dur,M.w.τ+g,sqrt_pos.mpr he,?_,?_⟩
  · exact { s.wave with
      τ₀ := add_nonneg s.wave.τ₀ he.le
      speed := by unfold g; linarith only }
  rw [s.velocity,sq_sqrt he.le]
  exact (add_assoc _ _ _).le

end Arc.Shield

end Coin.Trails
end PL01.Family
