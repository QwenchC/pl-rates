import Papers.TrailScale
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Trails

open Seeds
namespace Kit.Safe
variable {z : Kit} (s : Safe z)
include s

lemma identity : 2*z.D-(z.w.c+z.w.η^2*z.T)^2=z.w.η*z.margin := by
  have h : 2*z.w.a*z.w.d/z.w.m=z.w.c₀^2*(1+2*z.w.c*z.w.η^2) := by
    rw [div_eq_iff s.mp.ne',mul_assoc (z.w.c₀^2),mul_comm (1+_),s.scale,s.abs₀]
    have hv := div_mul_cancel₀ (z.w.a*z.w.d) s.Wp.ne'
    linarith only [hv]
  have he : 2*z.D=z.w.c₀^2*(1+2*z.w.c*z.w.η^2)-z.w.η*(2*(z.w.a*z.Y+z.N)/z.w.m) := by
    rw [←h,Kit.D,Kit.h]
    ring
  rw [he,margin,Warp.c]
  ring

lemma travel : z.w.τ+z.w.η^3*((z.w.η*z.D)+
    (z.w.η^2*z.Q)/(2*z.lo*(z.w.η*z.D))) ≤ z.dur := by
  have hi : z.w.c+z.w.η^2*z.T ≤ √(2*z.D) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [s.identity,mul_pos s.η s.speed]
  have hd : z.w.η^2*z.Q/(2*z.lo*(z.w.η*z.D))=z.w.η*(z.Q/(2*z.lo*z.D)) := by
    field_simp [s.η.ne',s.D.ne',s.lo.ne']
  rw [hd,Warp.τ,Kit.dur]
  rw [T] at hi
  linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg z.w.η)]

lemma wave :
    Wave (z.w.η^3) z.dur z.lo z.w.τ (z.H/z.w.x-z.b/z.w.m)
      (z.H^2/z.w.x+z.b^2/z.w.m) z.H := by
  have hd := s.D
  have he := s.η
  have ha := s.a
  have hm := s.mp
  rw [s.d0,s.q0]
  refine ⟨by positivity,⟨by unfold Kit.dur; positivity,s.dur.le⟩,s.lo,
    mul_nonneg s.c.le (sq_nonneg _),by positivity,?_,?_,?_,s.travel⟩
  · unfold Q
    positivity
  · rw [Kit.dur,mul_pow,sq_sqrt (by positivity : 0 ≤ 2*z.D)]
    ring
  · rw [H]
    linarith only [mul_le_mul_of_nonneg_left s.side he.le]
end Kit.Safe

end PL01.Family.Coin.Trails
