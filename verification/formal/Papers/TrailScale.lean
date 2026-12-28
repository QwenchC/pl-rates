import Papers.TrailKit
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Trails

open Seeds
namespace Kit.Safe
variable {z : Kit} (s : Safe z)
include s
lemma Wp : 0 < W z.w.a := by unfold W; linarith only [s.a]
lemma den : 0 < 1+2*z.w.c*z.w.η^2 := by have := s.c; positivity
lemma rho : 0 < z.w.ρ := one_div_pos.mpr s.den
lemma mp : 0 < z.w.m := mul_pos (mul_pos (by norm_num) s.Wp) s.rho
lemma xp : 0 < z.w.x := div_pos s.mp s.a
lemma abs₀ : z.w.c₀^2=z.w.a*z.w.d/W z.w.a :=
  Real.sq_sqrt (div_nonneg (mul_nonneg s.a.le s.dir.le) s.Wp.le)
lemma scale : z.w.m*(1+2*z.w.c*z.w.η^2)=2*W z.w.a := by
  rw [Warp.m,Warp.ρ,mul_assoc,div_mul_cancel₀ _ s.den.ne',mul_one]
lemma inv : 1/z.w.x=z.w.a/z.w.m := by
  rw [Warp.x]
  field_simp [s.a.ne',s.mp.ne']
lemma velocity : 2/z.w.x+1/z.w.m=1/2+z.w.τ := by
  rw [show 2/z.w.x=2*(1/z.w.x) by ring,s.inv,←mul_div_assoc,←add_div,div_eq_iff s.mp.ne',
    Warp.τ]
  have he := s.scale
  unfold W at he
  linarith only [he]
lemma sum : z.w.x+z.w.m=z.w.m*W z.w.a := by
  rw [Warp.x,W]
  apply mul_right_cancel₀ s.a.ne'
  rw [add_mul,div_mul_cancel₀ _ s.a.ne']
  linear_combination -2*z.w.m*s.sq
lemma rate : 1-z.w.η^3*z.price=1-2*W z.w.a^2*z.w.η^3+z.w.η^5*z.coeff := by
  have he := s.scale
  rw [Warp.m] at he
  rw [price,s.sum,Warp.m,g,coeff]
  linear_combination -z.w.η^3*W z.w.a*he
lemma d0 : z.H/z.w.x-z.b/z.w.m=z.w.η*z.D := by
  rw [H,b,Kit.D,Warp.x]
  field_simp [s.mp.ne',s.a.ne']
lemma q0 : z.H^2/z.w.x+z.b^2/z.w.m=z.w.η^2*z.Q := by
  rw [H,b,Q,Warp.x]
  field_simp [s.mp.ne',s.a.ne']
end Kit.Safe

end PL01.Family.Coin.Trails
