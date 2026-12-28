import Papers.SeedRadicals
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Seeds
variable {q : Plan} {c : Core} {G : ℝ}

namespace Recipe
structure Match (z : Recipe) (c : Core) : Prop where
  dm : z.dm=z.d+z.L*(z.a-z.d)
  aa : c.aa=z.t^2*(z.G-z.data.w₀*z.data.s₁^2/2)
  ap : c.ap=z.t*(z.a/2-2*z.i*z.a-z.width+z.a^2+z.data.w₀*W z.a*z.data.s₁-z.a)
  bp : c.bp=z.t*(-z.a/2-2*z.i+3*z.a-z.data.w₀*W z.a*z.data.s₁)
  cp₁ : (1-z.a)*z.base+z.p*W z.a-2*z.i*z.a-z.a=0
  ah : c.ah=z.t*(-2*z.data.m₁*z.a-z.L*z.a)
  bh : -2*z.data.m₁+2*z.L*z.a=0
  ch : z.data.m₁*W z.a-2*z.data.m₁*z.a-z.L*z.a=0

namespace Safe
variable {z : Recipe} (s : Safe z)
include s

omit s in
lemma prob : z.plan.w=z.data.w₀+z.t*z.w₁ := by
  change z.p'*(1-z.p')=z.a*(1-z.a)+z.t*z.w₁
  unfold Recipe.p' Recipe.w₁
  ring
lemma b : z.plan.bf=W z.a+z.t*z.b₁ := by
  change z.b+z.s*(1-z.p')=_
  rw [Recipe.b,s.expand_v,Recipe.V₁,Recipe.b₁,Recipe.b₂,Recipe.base,Recipe.s,Recipe.p']
  unfold W
  linear_combination z.t*s.a
lemma scales (d : Match z c) : Scales z.plan c z.G z.data := by
  refine ⟨?_,rfl,?_,rfl,s.expand_u,rfl,s.expand_v,rfl,?_,rfl,s.b,rfl,prob,d.aa,?_,
    d.bp,?_,d.cp₁,d.ah,d.bh,d.ch,?_⟩
  · change z.η^3=(z.K*z.η)^3*(1/z.K^3)
    field_simp [s.K.ne']
  · change z.a-z.t*z.width=z.a+z.t*(-z.width)
    ring
  · change z.L*(z.t*z.m)=z.t*(z.L*z.m)
    ring
  · rw [d.ap]; rfl
  · change (1-z.a)*W z.a-z.a=0
    unfold W
    linear_combination -2*s.a
  · change 1-1/4-z.a*(1-z.a)/2*W z.a^2=(1-z.a)/2
    unfold W
    linear_combination (2*z.a^2-1/2)*s.a
end Safe
end Recipe

end PL01.Family.Coin.Seeds
