import Papers.TrailTables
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

open Seeds Oracle Module Coin.Finite
variable {K η p : ℝ} {n : ℕ}

def benchmark (a η c : ℝ) := 1-2*W a^2*η^3+η^5*c

theorem two_witness [FiniteDimensional ℝ E]
    (ha : 0 ≤ a) (ha2 : a^2=1/2) (hk : 0 ≤ K)
    (hk3 : K^3=2*W a^2) (he : 0<η) (he' : η ≤ 1/6000)
    (hp : p=η^3/(1+η^3)) (M N : Alg E) (dim : 9 ≤ finrank ℝ E) :
    ∃ F : Smooth E, ConvexPL p F ∧ F.f 0=1 ∧
      benchmark a η (shortKit a K η).coeff ≤ F.f (query F M 2) ∧
      benchmark a η (shortKit a K η).coeff ≤ F.f (query F N 2) := by
  let w := forTwo a K η
  have s : w.game.Safe := waveBi ha ha2 hk hk3 he he'
  have u : w.Short := shortBi ha ha2 hk hk3 he he'
  let d := √(η^3)
  have hd : d^2=η^3 := sq_sqrt (by positivity)
  have hv : 0<d := sqrt_pos.mpr (by positivity)
  have H : ∀ l r, Market E d w.x w.game.price {l,r} :=
    both (Warp.small s u hd) (Warp.large s u hd) u.cover
  obtain ⟨F,hF,h₀,h₁,h₂⟩ := dimension_nine M N hv s.xp H dim
  have hrate : 1-d^2*w.game.price=benchmark a η (shortKit a K η).coeff := by
    rw [hd]
    exact s.rate
  rw [hrate] at h₁ h₂
  rw [hd] at hF
  subst p
  exact ⟨F,hF,h₀,h₁,h₂⟩

theorem two_dim
    (ha : 0 ≤ a) (ha2 : a^2=1/2) (hk : 0 ≤ K)
    (hk3 : K^3=2*W a^2) (he : 0<η) (he' : η ≤ 1/6000)
    (hp : p=η^3/(1+η^3)) (hn : 9 ≤ n) :
    benchmark a η (shortKit a K η).coeff ≤ dimensional p 2 2 n := by
  apply le_csInf ⟨1,risks_one _ (by decide)⟩
  rintro r ⟨_,M,w,hw,hs,h⟩
  obtain ⟨F,hF,h₀,h₁,h₂⟩ := two_witness ha ha2 hk hk3 he he' hp (M 0) (M 1)
    (by simpa [Space] using hn)
  have hh := h F hF h₀
  rw [Fin.sum_univ_two] at hs hh
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ (hw 0),
    mul_le_mul_of_nonneg_left h₂ (hw 1),congrArg (fun t => t*benchmark a η (shortKit a K η).coeff) hs]

theorem two_lower
    (ha : 0 ≤ a) (ha2 : a^2=1/2) (hk : 0 ≤ K)
    (hk3 : K^3=2*W a^2) (he : 0<η) (he' : η ≤ 1/6000)
    (hp : p=η^3/(1+η^3)) :
    benchmark a η (shortKit a K η).coeff ≤ finiteValue p 2 2 :=
  (two_dim ha ha2 hk hk3 he he' hp (le_rfl : 9 ≤ (9:ℕ))).trans
    (at_dim _ (by decide) _ _)

end Coin.Trails
end PL01.Family
