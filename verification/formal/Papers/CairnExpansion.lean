import Papers.CairnGuard
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}

lemma coeff_x : X^2/M=2*a := by
  rw [←inv_a,div_eq_div_iff mp.ne' ap.ne']
  linarith only [Micro.ca₂]
lemma coeff_A : X^2*(X/Y)+X*Y=m := by
  have hx := xp
  have hy := yp
  have := ap
  rw [m,← plus_a]
  field_simp
  linarith only [Micro.ca₂,Micro.y₂]
lemma coeff_B : 2*Y^2*(Y/X)+X*Y=m := by
  have hx := xp
  have := yp
  rw [m,W]
  field_simp
  linarith only [Micro.ca₂,Micro.y₂]
lemma sum_K : X^2+Y^2=K := by rw [Micro.vec_units,K,M];ring
namespace Aim
variable (G : Aim D)

def benefit := 4*W^2*G.γ+gain D.S.c D.S.data-2*a*D.S.data.α-D.cost-G.toll

def square :=
  X^2*(D.horiz G.γ^2+D.S.data.U^2+D.S.data.Xc^2)/2+
    Y^2*(D.vert G.γ^2+D.S.c^2)+X^2*G.γ^2/2-
    X*Y*D.S.data.U*D.vert G.γ-X*Y*D.S.data.Xc*D.S.c+X*Y*D.S.c*G.γ

lemma profit :
    X^2*D.horiz G.γ+2*Y^2*D.vert G.γ-X^2*G.γ-X*Y*(D.S.data.U+D.S.c)+
      (D.cost+G.toll)= -G.benefit := by
  rw [horiz,vert,benefit,gain,Noise.n]
  have h := sum_K
  rw [K] at h
  linear_combination D.S.data.α*coeff_x-D.S.data.U*coeff_A-D.S.c*coeff_B-2*G.γ*h

lemma payoff (s : ℝ) :
    G.J₀ s=K-s^2*G.benefit+s^4*G.square := by
  simp only [J₀,spike,tail,edge,amplitude,dot_quad,sq_quad,square]
  linear_combination sum_K+s^2*G.profit

lemma small_cost (h : b<G.benefit) :
    ∀ᶠ s in 𝓝 (0:ℝ),G.J₀ s≤K-s^2*b := by
  have hc : ContinuousAt (fun s : ℝ => G.benefit-s^2*G.square) 0 := by fun_prop
  filter_upwards [hc.eventually (lt_mem_nhds (by simpa using h :
    b<G.benefit-(0:ℝ)^2*G.square))] with s hs
  rw [G.payoff]
  linarith only [mul_le_mul_of_nonneg_left (le_of_lt hs) (sq_nonneg s)]
end Aim

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
