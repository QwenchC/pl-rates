import Papers.SeedMatch
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Seeds
variable {q : Plan} {c : Core} {G : ℝ}

namespace Recipe.Safe
variable {z : Recipe} (s : Safe z)
include s

lemma sum : z.U+z.V+z.a=W z.a+z.t^2*(z.U₂+z.V₂) := by
  rw [s.expand_u,s.expand_v,Recipe.U₁,Recipe.V₁,W]
  ring
lemma correction : 2*W z.a^2-z.k=z.η^2*z.k₂ := by
  rw [Recipe.k,Recipe.k₂,Recipe.step]
  field_simp [s.K.ne']
  have he := s.sum
  rw [Recipe.t] at he
  linear_combination -4*W z.a*z.K*he
lemma value (g : Good z.plan) :
    z.plan.value=1-2*W z.a^2*z.η^3+z.η^5*z.top := by
  have h : 0 < 1+2*(z.t^3*z.R) := g.den
  change 1-z.k*z.η^3/(1+2*(z.t^3*z.R))=_
  rw [Recipe.top,show 1+2*z.t^3*z.R=1+2*(z.t^3*z.R) by ring]
  apply mul_right_cancel₀ h.ne'
  rw [sub_mul,div_mul_cancel₀ _ h.ne',add_mul,mul_assoc (z.η^5),div_mul_cancel₀ _ h.ne']
  unfold Recipe.t
  linear_combination z.η^3*s.correction
end Recipe.Safe

end PL01.Family.Coin.Seeds
