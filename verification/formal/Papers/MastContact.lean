import Papers.MastCont
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X₀ Y₀ : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {X Y : Panel N} {R₀ : Device N k}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}

variable {P : E → Panel N}

lemma GoodAt.contact (h : GoodAt R₀ δ (P x₀)) (hp : DifferentiableAt ℝ P x₀)
    (hc : ∀ᶠ x in 𝓝 x₀,Clean k (P x)) :
    HasFDerivAt (fun x => quoteAt R₀ (δ,P x₀) (P x)-height R₀ (δ,P x)) (0 : E →L[ℝ] ℝ) x₀ := by
  let f := fun x => quoteAt R₀ (δ,P x₀) (P x)-height R₀ (δ,P x)
  have h₀ : f x₀=0 := sub_eq_zero.mpr h.2.1.eq
  have ht : ContinuousAt (fun x => (δ,P x)) x₀ := continuousAt_const.prodMk hp.continuousAt
  have hu : Tendsto (fun x => quoteAt R₀ (δ,P x₀)-quoteAt R₀ (δ,P x)) (𝓝 x₀) (𝓝 0) := by
    have he := (tendsto_const_nhds (x:=quoteAt R₀ (δ,P x₀))).sub (h.1.tendsto.comp ht.tendsto)
    rwa [sub_self] at he
  obtain ⟨c,hc₀,hC⟩ := isBigO_iff'.mp hp.isBigO_sub
  apply HasFDerivAt.of_isLittleO
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [hc,hp.continuousAt.eventually h.2.2,hC,
    hu.norm.eventually (gt_mem_nhds (show ‖(0:Panel N →L[ℝ] ℝ)‖<ε/c by rw [norm_zero];positivity))]
    with x hX ha hb hd
  change ‖f x-f x₀-(0:E →L[ℝ] ℝ) (x-x₀)‖≤_
  have hY := ha hX
  have hlo := h.2.1.holds hY
  have he := hY.delta h.2.1
  rw [map_sub] at he
  have hf : 0≤f x := sub_nonneg.mpr hlo
  let d := quoteAt R₀ (δ,P x₀)-quoteAt R₀ (δ,P x)
  have hh : f x≤d (P x-P x₀) := by
    rw [map_sub,sub_apply,sub_apply,hY.eq,h.2.1.eq]
    unfold f
    linarith only [he,hY.eq]
  rw [h₀,zero_apply,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hf]
  apply (hh.trans ((le_abs_self _).trans (d.le_opNorm _))).trans
  calc
    _ ≤ ε/c * (c*‖x-x₀‖) := mul_le_mul hd.le hb (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

end PL01.Family.Coin.Fixed.Core.Star
