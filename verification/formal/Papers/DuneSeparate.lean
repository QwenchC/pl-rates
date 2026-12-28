import Papers.DuneTree
import Papers.DuneBlend
open Real Set Filter Asymptotics MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {i j l n k d : ℕ} {p a₁ b c t x y z w r s u v h η θ ε δ γ α β₀ τ : ℝ}

lemma resists (hd : 0<δ) (hε : 0≤ε) (hr : 0≤r) (h : r<V (δ/(1+δ)) ε)
    {n : ℕ} [NeZero n] (T : Fin n → Trial) :
    ∃ A : Desk (δ/(1+δ)) ε, ∀ i,r<A.loss (T i) := by
  by_contra! H
  have h₁ : ∀ x∈results (δ/(1+δ)) ε T,∃ i,x i≤r := by
    rintro _ ⟨A,rfl⟩
    exact H A
  obtain ⟨C,hc,hs,H₀⟩ := Fixed.separate (convex hd hε T) h₁
  have ht (A : Desk (δ/(1+δ)) ε) : ∑ i,C i*A.loss (T i)≤r :=
    H₀ _ ⟨A,rfl⟩
  exact h.not_ge (value_le (fun _ => Many.min_le (lottery T C hc hs hr ht)))

end PL01.Family.Coin.Noise.OracleGame
