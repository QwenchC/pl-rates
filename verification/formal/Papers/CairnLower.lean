import Papers.CairnTotal
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}

section
variable {T : Type} [TopologicalSpace T] {f g j : T → ℝ}
@[fun_prop] lemma cont_angle (D : Deck) (γ : ℝ) (hf : Continuous f)
    (hg : Continuous g) (hj : Continuous j) :
    Continuous (fun z => D.angle γ (f z) (g z) (j z)) := by unfold angle;fun_prop
@[fun_prop] lemma cont_partial (D : Deck) (γ : ℝ) (i : D.Id) (hf : Continuous f)
    (hg : Continuous g) (hj : Continuous j) :
    Continuous (fun z => D.partialFee γ (f z) (g z) (j z) i) := by unfold partialFee;fun_prop
end
namespace Aim
variable (G : Aim D)

lemma uniform_cut (hu : u<1) (i : D.Id) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ w∈G.box.arena, u*(M*(1-D.weight i)+s*D.time i) ≤
      D.cut G.γ s w.1 w.2 i := by
  rcases (D.weight_mem i).2.eq_or_lt with hw|hw
  · by_cases he : D.time i=0
    · exact Eventually.of_forall fun s w _ => by
        rw [D.except hw he,D.last_time,D.last_weight,D.last_cut];simp
    have ht := lt_of_le_of_ne (D.time_nn i) (Ne.symm he)
    have H := strict_region (f:=fun _ (_ : ℝ × ℝ) => u*D.time i)
      (g:=fun s w => D.time i/M*D.angle G.γ s w.1 w.2+s*D.partialFee G.γ s w.1 w.2 i)
      G.box.compact continuous_const (by fun_prop) (by
        intro w _
        rw [D.angle_zero,zero_mul,add_zero,div_mul_cancel₀ _ mp.ne']
        exact mul_lt_of_lt_one_left ht hu)
    filter_upwards [H.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hh hs w h
    rw [D.cut_formula,split,hw]
    linear_combination mul_le_mul_of_nonneg_left (hh w h).le (mem_Ioi.mp hs).le
  have H := strict_region (f:=fun s (_ : ℝ × ℝ) => u*(M*(1-D.weight i)+s*D.time i))
    (g:=fun s w => (1-D.split s i)*D.angle G.γ s w.1 w.2+s^2*D.partialFee G.γ s w.1 w.2 i)
    G.box.compact (by fun_prop) (by unfold split;fun_prop) (by
      intro w _
      rw [D.angle_zero,split]
      simp only [zero_mul,zero_div,add_zero,sub_zero,zero_pow (by decide : 2≠0)]
      rw [mul_comm _ M]
      exact mul_lt_of_lt_one_left (mul_pos mp (sub_pos.mpr hw)) hu)
  filter_upwards [H.filter_mono nhdsWithin_le_nhds] with s hh w hw
  rw [D.cut_formula]
  exact (hh w hw).le

lemma positive_fare :
    ∀ᶠ s in 𝓝 (0:ℝ),∀ w∈G.box.arena, 0<G.toll+D.fare G.γ s w.1 w.2 := by
  apply pos_region G.box.compact (f:=fun s w => G.toll+D.fare G.γ s w.1 w.2)
  · unfold fare edge Deck.extra bill
    fun_prop
  intro w hw
  rw [D.fare_zero]
  exact add_pos_of_pos_of_nonneg G.pos (mul_nonneg wp.le hw.2.1)

lemma cost_bound (hu : u<1) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ l ρ,D.Run G.γ s l ρ →
    ∀ w∈G.box.arena, u*(M*(1-D.b₀ ρ)+s*D.clock ρ) ≤ G.right s l ρ w.1 w.2 := by
  filter_upwards [eventually_all.mpr (G.uniform_cut hu),G.positive_fare.filter_mono nhdsWithin_le_nhds]
    with s hh he l ρ hr w hw
  rw [G.cut_mean hr]
  have h := hr.prob.compare (f:=fun i => u*(M*(1-D.weight i)+s*D.time i))
    (g:=D.cut G.γ s w.1 w.2) (fun i _ => hh i w hw)
  rw [avg_scale,avg_add,avg_scale,avg_sub,hr.prob.const,avg_scale] at h
  exact h.trans (le_add_of_nonneg_left (add_nonneg hr.b_nn (mul_nonneg (sq_nonneg _) (he w hw).le)))
end Aim

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
