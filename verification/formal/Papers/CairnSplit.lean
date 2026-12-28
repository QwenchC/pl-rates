import Papers.CairnLower
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}
namespace Aim
variable (G : Aim D)

lemma give (hd : d∈Ioo (0:ℝ) G.δ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ l ρ,D.Run G.γ s l ρ →
    ∃ x∈Icc (0:ℝ) d, s*x≤D.inFee G.γ s l ρ ∧
      ∀ w∈G.box.arena,s*(d-x)≤G.right s l ρ w.1 w.2 := by
  have hc := G.point.1
  have hn := div_pos hd.1 hc
  have hu := (div_lt_one hc).mpr hd.2
  filter_upwards [G.cost_bound hu,G.readings,self_mem_nhdsWithin] with s h₀ h₁ hs l ρ h
  let x := min d (D.inFee G.γ s l ρ/s)
  have hp := mem_Ioi.mp hs
  refine ⟨x,⟨le_min hd.1.le (div_nonneg h.a_nn hp.le),min_le_left _ _⟩,
    (le_div_iff₀' hp).mp (min_le_right _ _),fun w hw => ?_⟩
  have he := h₀ l ρ h w hw
  rcases le_total d (D.inFee G.γ s l ρ/s) with ht|ht
  · unfold x
    rw [min_eq_left ht,sub_self,mul_zero]
    exact (mul_nonneg hn.le (add_nonneg
      (mul_nonneg mp.le (sub_nonneg.mpr (D.avg_weight h.prob).2))
      (mul_nonneg hp.le (D.clock_mem h.prob).1))).trans he
  have hv := mul_le_mul_of_nonneg_left (h₁ l ρ h).2.le hn.le
  rw [←mul_assoc (d/G.δ) G.δ,div_mul_cancel₀ _ hc.ne'] at hv
  unfold x
  rw [min_eq_right ht,mul_sub,mul_div_cancel₀ _ hp.ne']
  linarith only [hv,he,mul_le_of_le_one_left h.a_nn hu.le]

lemma out_nonneg :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ l ρ,D.Run G.γ s l ρ →
    ∀ w∈G.box.arena,0≤G.right s l ρ w.1 w.2 := by
  simpa only [zero_mul] using G.cost_bound (show (0:ℝ)<1 by norm_num)
end Aim

structure Speed (G : Aim D) where
  size : ℝ
  gain : ℝ
  push : ℝ
  size_mem : size∈Ioo (0:ℝ) G.δ
  raise : G.γ<gain
  pos : 0<push
  less : gain^2<2*(size/X^2-push/2)

theorem speed (G : Aim D) (h : G.γ<√(a*G.δ/W)) : Nonempty (Speed G) := by
  have hp := ap
  have hw := wp
  have hx := xp
  have ht : 0<G.δ := G.point.1
  have hn := G.rate
  have he : G.γ^2<a*G.δ/W :=
    (sq_lt_sq₀ hn (sqrt_nonneg _)).mpr h |>.trans_eq (sq_sqrt (by positivity))
  have hu : G.γ^2*X^2/2<G.δ := by
    have h₀ := mul_lt_mul_of_pos_right ((lt_div_iff₀ hw).mp he) (sq_pos_of_pos hx)
    have h₁ : a*G.δ*X^2=G.δ*(2*W) := by rw [mul_right_comm,Micro.ca₂,M,mul_comm]
    rw [h₁] at h₀
    apply lt_of_mul_lt_mul_right _ hw.le
    linarith only [h₀]
  obtain ⟨x,hx₀,hx₁⟩ := exists_between hu
  have hd : 0<x := lt_of_le_of_lt (by positivity) hx₀
  have hh : G.γ<√(2*x/X^2) := by
    rw [←sq_lt_sq₀ hn (sqrt_nonneg _),sq_sqrt (by positivity),lt_div_iff₀ (by positivity)];linarith only [hx₀]
  obtain ⟨y,hy,hy'⟩ := exists_between hh
  have ht' : y^2<2*x/X^2 := ((sq_lt_sq₀ (hn.trans hy.le) (sqrt_nonneg _)).mpr hy').trans_eq (sq_sqrt (by positivity))
  exact ⟨x,y,(2*x/X^2-y^2)/2,⟨hd,hx₁⟩,hy,by linarith,
    by linear_combination ht'/2⟩

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
