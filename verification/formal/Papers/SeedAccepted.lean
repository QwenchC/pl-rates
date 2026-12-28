import Papers.SeedLoss
import Papers.SeedSafeTri
import Papers.SeedSafeBi
import Papers.SeedPaidTri
import Papers.SeedPaidBi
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

variable {a K η p : ℝ} {c : Core} {z : Recipe}
structure Accepted (z : Recipe) (c : Core) : Prop where
  safe : z.Safe
  good : Good z.plan
  retain : Retention z.plan c
  budget : Reserve z.plan c z.G
  nn : 0 ≤ z.plan.value

theorem bi_accepted (ha : 0 ≤ a) (ha2 : a^2=1/2) (hk : 0 ≤ K)
    (hk3 : K^3=2*W a^2) (he : 0<η) (he' : η ≤ 1/6000) :
    Accepted (bi a K η) (two (bi a K η).plan) := by
  obtain ⟨s,l⟩ := safeBi ha ha2 hk hk3 he he'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := paidBi ha ha2 hk hk3 he he'
  have d := bi_match ha2 K η
  have g := s.good l d.dm
  refine ⟨s,g,?_,(s.scales d).reserve g rfl h₁ h₂ h₃,h₅⟩
  exact Or.inl ⟨rfl,(mul_nonneg (by norm_num) g.lo).trans h₄⟩

theorem tri_accepted (ha : 0 ≤ a) (ha2 : a^2=1/2) (hk : 0 ≤ K)
    (hk3 : K^3=4*W a/a) (he : 0<η) (he' : η ≤ 1/6000) :
    Accepted (tri a K η) (three (tri a K η).plan) := by
  obtain ⟨s,l⟩ := safeTri ha ha2 hk hk3 he he'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := paidTri ha ha2 hk hk3 he he'
  have d := tri_match ha2 K η
  have g := s.good l d.dm
  refine ⟨s,g,?_,(s.scales d).reserve g rfl h₁ h₂ h₃,h₅⟩
  refine Or.inr ⟨rfl,h₄,?_⟩
  rw [(s.scales d).width]
  change 2*((tri a K η).t*(-(-(tri a K η).width))) ≤ 1.708*(tri a K η).t
  rw [neg_neg]
  linarith only [mul_le_mul_of_nonneg_right h₆ s.t.le]

lemma Accepted.output (w : Accepted z c) (hp : p=z.η^3/(1+z.η^3)) (m : ConvexPL p F)
    (hf : F.f 0=1) : z.plan.expect F ≤ z.plan.value := by
  subst p
  exact upper w.good m hf w.safe.balanced w.retain w.budget

theorem Accepted.hilbert (w : Accepted z c) (hp : p=z.η^3/(1+z.η^3)) (m : ConvexPL p F)
    (hf : F.f 0=1) :
    z.plan.expect F ≤ 1-2*W z.a^2*z.η^3+z.η^5*z.top :=
  (w.output hp m hf).trans_eq (w.safe.value w.good)

end Coin.Seeds
end PL01.Family
