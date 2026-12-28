import Papers.TwinTouch
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ × E → ℝ} {D : ℝ × E →L[ℝ] ℝ} {P : E → ℝ} {U V : E}
  {X Y : ℝ → E} {a₀ b₀ : ℝ → ℝ}

lemma surface_limit (hd : HasStrictFDerivAt f D (0,U))
    (hx : Tendsto X (𝓝[>] (0:ℝ)) (𝓝 U)) (hy : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 V))
    (hg : ∀ᶠ δ in 𝓝[>] (0:ℝ),HasDerivAt (fun t : ℝ => P (X δ+t • Y δ)) (a₀ δ) 0 ∧
      ∀ᶠ t : ℝ in 𝓝 0, P (X δ+t • Y δ)-P (X δ)+δ*(f (δ,X δ+t • Y δ)-f (δ,X δ))≤ t*b₀ δ) :
    Tendsto (fun δ => (b₀ δ-a₀ δ)/δ) (𝓝[>] (0:ℝ)) (𝓝 (D (0,V))) := by
  have h₁ : Tendsto (fun δ => (δ,X δ)) (𝓝[>] (0:ℝ)) (𝓝 (0,U)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hx
  have h₂ : Tendsto (fun δ => (0,Y δ)) (𝓝[>] (0:ℝ)) (𝓝 ((0:ℝ),V)) :=
    tendsto_const_nhds.prodMk_nhds hy
  let g := fun δ => (b₀ δ-a₀ δ)/δ-D (0,Y δ)
  have h₃ : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hn : 0<‖V‖+1 := by positivity
    obtain ⟨r,hr,h⟩ := strict_ball hd (div_pos hε hn)
    filter_upwards [hg,h₁.eventually (ball_mem_nhds _ hr),
        hy.norm.eventually (gt_mem_nhds (show ‖V‖<‖V‖+1 by linarith)),self_mem_nhdsWithin]
      with δ H hX hY hδ
    rw [Real.dist_eq,sub_zero]
    exact (support_two (Set.mem_Ioi.mp hδ) hX h H.1 H.2).trans_lt
      ((mul_lt_mul_of_pos_left hY (div_pos hε hn)).trans_eq (div_mul_cancel₀ _ hn.ne'))
  have hl := h₃.add (D.continuous.continuousAt.tendsto.comp h₂)
  simpa only [g,Function.comp_apply,sub_add_cancel,zero_add] using hl

end PL01.Family.Coin.Fixed.Core.Star
