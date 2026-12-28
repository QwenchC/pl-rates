import Papers.CoveMiddle
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*} {L : Filter ι}
  {g : E → G} {x₀ v₀ : E} {D : E →L[ℝ] G}
  {X Y V : ι → E} {T : ι → ℝ}

lemma motion_limit (hd : HasStrictFDerivAt g D x₀)
    (hx : Tendsto X L (𝓝 x₀)) (hy : Tendsto Y L (𝓝 x₀))
    (ht : ∀ᶠ i in L,T i≠0)
    (he : Tendsto (fun i => (T i)⁻¹ • (X i-Y i)) L (𝓝 v₀)) :
    Tendsto (fun i => (T i)⁻¹ • (g (X i)-g (Y i))) L (𝓝 (D v₀)) := by
  have h := hd.isLittleO.comp_tendsto (hx.prodMk_nhds hy)
  have hb : (fun i => X i-Y i) =O[L] T := by
    refine isBigO_iff.mpr ⟨‖v₀‖+1,?_⟩
    filter_upwards [he.norm.eventually (gt_mem_nhds (show ‖v₀‖<‖v₀‖+1 by linarith)),ht] with i hi hne
    have hv := hi.le
    rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hne),mul_comm] at hv
    exact hv
  have hr := (h.trans_isBigO hb).tendsto_inv_smul_nhds_zero
  have hl := hr.add (D.continuous.continuousAt.tendsto.comp he)
  simp only [Function.comp_apply,zero_add,map_smul] at hl
  simp only [smul_sub,sub_add_cancel] at hl
  simp only [smul_sub]
  exact hl

lemma along_step (hd : HasStrictFDerivAt g D x₀) (hx : Tendsto X L (𝓝 x₀))
    (hv : Tendsto V L (𝓝 v₀)) (ht : Tendsto T L (𝓝 0)) (he : ∀ᶠ i in L,T i≠0) :
    Tendsto (fun i => (T i)⁻¹ • (g (X i+T i • V i)-g (X i))) L (𝓝 (D v₀)) := by
  apply motion_limit hd _ hx he
  · apply hv.congr'
    filter_upwards [he] with i hi
    rw [add_sub_cancel_left,inv_smul_smul₀ hi]
  simpa only [zero_smul,add_zero] using hx.add (ht.smul hv)

lemma slope_right {f : ℝ → E} {v : E} (hd : HasDerivAt f v 0) :
    Tendsto (fun t : ℝ => t⁻¹ • (f t-f 0)) (𝓝[>] (0:ℝ)) (𝓝 v) := by
  simpa only [zero_add] using hd.tendsto_slope_zero.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsWithin_mono _ fun _ h => ne_of_gt h)

end PL01.Family.Coin.Fixed.Core.Star
