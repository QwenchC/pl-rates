import Papers.SeedRecipe
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Seeds
variable {q : Plan} {c : Core} {G : ℝ}

namespace Recipe.Safe
variable {z : Recipe} (s : Safe z)
include s
lemma t : 0 < z.t := mul_pos s.K s.η
lemma solve_u : z.U^2+z.t*z.dm*z.U=z.a^2-z.G*z.t^2 := by
  have h := Real.sq_sqrt (show 0 ≤ z.t^2*z.dm^2+4*z.rawU from
    add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (by norm_num) s.up.le))
  unfold U
  change _=z.rawU
  linear_combination h/4
lemma solve_v : z.V^2=1+z.t*z.U-z.G*z.t^2 := Real.sq_sqrt s.vp.le
lemma expand_u : z.U=z.a+z.t*z.U₁ := by
  have h : (z.U-(z.a-z.a*z.t/2))*z.den₀ =
      z.t^2*(z.a^2*(z.μ+1/4-z.t*z.μ/2)-z.G) := by
    have e := s.solve_u
    unfold Recipe.den₀
    unfold dm at e ⊢
    linear_combination e
  rw [U₁,U₂]
  field_simp [s.den₀.ne']
  linarith only [h]
lemma expand_v : z.V=1+z.t*z.V₁ := by
  have h : (z.V-(1+z.t*z.a/2))*z.den₁ =
      z.t^2*(-z.a/2-z.G-z.a^2/4+z.t*z.U₂) := by
    have e := s.solve_v
    rw [s.expand_u,U₁] at e
    unfold Recipe.den₁
    linear_combination e
  rw [V₁,V₂]
  field_simp [s.den₁.ne']
  linarith only [h]
lemma balanced : Balanced z.plan z.G := by
  constructor
  · exact s.a
  · change z.U^2+z.t*z.dm*z.U=1/2-z.G*z.t^2
    rw [s.solve_u,s.a]
  · exact s.solve_v
  · exact div_mul_cancel₀ _ s.mid.ne'
  · rfl
  · rfl
lemma exact_gain : z.k*z.η^3=z.t*z.plan.sigma*(1-(1-z.step)^2)-z.t^2/4*(2*z.step^2/z.η^3) := by
  rw [k,Plan.sigma]
  change _=z.t*(z.U+z.V+z.a)*(1-(1-z.step)^2)-_
  unfold Recipe.t step
  field_simp [s.η.ne',s.K.ne']
  ring
lemma good (b : Bounds z) (h : z.dm=z.d+z.L*(z.a-z.d)) : Good z.plan := by
  refine ⟨b.a,⟨s.t,b.t⟩,pow_pos s.η 3,b.u,b.ω,b.M,b.k,b.m,b.L,b.p,b.β,b.h,⟨b.d,?_⟩,
    b.b₀,b.bf,b.c₀,b.c₁,b.c₂,b.step,s.exact_gain,h,?_,
    mul_nonneg (pow_nonneg s.t.le _) b.R,s.mid.le⟩
  · exact sub_le_self _ (mul_nonneg s.t.le b.width)
  · exact add_nonneg zero_le_one (mul_nonneg s.t.le b.u)
end Recipe.Safe

end PL01.Family.Coin.Seeds
