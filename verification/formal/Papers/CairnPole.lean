import Papers.CairnSplit
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}

lemma pole_sq : ‖pole‖^2=1/2 := by
  have hm := Micro.ca₂
  have hx := xp
  have hy := yp
  have hc := mp
  have h₀ : 1/X^2=a/M := by rw [div_eq_div_iff (by positivity) hc.ne'];linarith only [hm]
  have h₁ : 1/Y^2=1/M := by rw [Micro.y₂]
  rw [pole,sq_quad,div_pow,div_pow,one_pow,h₀,h₁,M,W]
  have := ap
  field_simp
  ring
lemma pole_spike (D : Deck) (γ s : ℝ) :
    ⟪D.spike γ s,pole⟫=1+s^2*(D.S.data.α/M-γ) := by
  rw [pole,spike,dot_quad,amplitude,horiz]
  have := xp
  have := yp
  field_simp
  ring
lemma pole_tail (D : Deck) (γ s : ℝ) : ⟪D.tail γ s,pole⟫=1-γ*s^2 := by
  rw [pole,tail,dot_quad,vert]
  have := xp
  have := yp
  field_simp
  ring
lemma pole_push (p t : ℝ) : ⟪push p t,pole⟫=(p-t)/M := by
  rw [pole,push,dot_quad]
  have := xp
  have := yp
  have := mp
  have := ap
  have he : p/Y*(1/Y)=p/M := by rw [←Micro.y₂];ring
  have hf : -t/(a*X)*(1/X)= -t/M := by rw [←Micro.ca₂];ring
  rw [he,hf];ring

lemma pole_barrier (γ s q r : ℝ) : ⟪barrier γ s q r,pole⟫=1-γ*s^2 := by
  have h₁ : ⟪extra q r,pole⟫=0 := by
    change ⟪push (bill q r) (bill q r),pole⟫=_
    rw [pole_push,sub_self,zero_div]
  have h₂ : ⟪e₃,pole⟫=0 := by rw [pole,e₃_quad]
  rw [barrier,inner_add_left,real_inner_smul_left,inner_add_left,real_inner_smul_left,
    h₁,h₂,edge,pole,dot_quad]
  have := xp
  field_simp
  ring

lemma pole_plane (D : Deck) (γ : ℝ) (hs : 0≤ s) (i : D.Id) :
    1-γ*s^2≤⟪D.plane γ s i,pole⟫ := by
  have he : D.split s i+D.weight i*D.J i≤1 := by
    rw [split]
    linarith only [D.idx_time i,div_nonneg (mul_nonneg hs (D.time_nn i)) mp.le]
  rw [plane,inner_add_left,real_inner_smul_left,pole_push,inner_add_left,real_inner_smul_left,
    show ⟪e₃,pole⟫=0 by rw [pole,e₃_quad],inner_add_left,real_inner_smul_left,
    diff,inner_sub_left,pole_spike,pole_tail,pay,rel,addP]
  have hh := D.S.valid.extra
  have hw := mp
  linear_combination (s^2*D.S.data.α/M)*he

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
