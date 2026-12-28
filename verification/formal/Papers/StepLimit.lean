import Papers.StepScale
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

lemma Constants.mass_cont (R : Constants N) : Continuous (R.mass) := by unfold mass;fun_prop
lemma Constants.amp_cont (R : Constants N) : ContinuousAt R.amp 0 := by
  unfold amp
  exact continuousAt_const.div R.mass_cont.continuousAt (by norm_num)

theorem Constants.local_scale (R : Constants N) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Scale R δ (R.amp δ) := by
  have h1 : ∀ᶠ δ in 𝓝 (0:ℝ), 1 < R.amp δ :=
    R.amp_cont.eventually (lt_mem_nhds (by rw [R.amp_zero];linarith only [R.wp]))
  have h2 : ∀ᶠ δ in 𝓝 (0:ℝ), R.amp δ < R.L/2 :=
    R.amp_cont.eventually (gt_mem_nhds (by rw [R.amp_zero];linarith only [R.large]))
  have h3 : ∀ᶠ δ in 𝓝 (0:ℝ), 0 < R.mass δ :=
    R.mass_cont.continuousAt.eventually (lt_mem_nhds (by norm_num))
  have h4 : ∀ᶠ δ in 𝓝 (0:ℝ), R.mass δ < 1 :=
    R.mass_cont.continuousAt.eventually (gt_mem_nhds (by norm_num))
  have h5 : ∀ᶠ δ in 𝓝 (0:ℝ), R.mass δ < 1/2+R.κ*R.η^2 :=
    R.mass_cont.continuousAt.eventually (gt_mem_nhds (by
      rw [R.mass_zero];exact lt_add_of_pos_right _ (mul_pos R.spent (sq_pos_of_pos R.radius))))
  have h6 : ∀ᶠ δ in 𝓝 (0:ℝ), δ*R.B < 1 :=
    (show Continuous (fun δ : ℝ => δ*R.B) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp))
  have h7 : ∀ᶠ δ in 𝓝 (0:ℝ), δ^2*(R.amp δ*weight N)<1/2 :=
    (show ContinuousAt (fun δ : ℝ => δ^2*(R.amp δ*weight N)) 0 by
      have := R.amp_cont;fun_prop).eventually (gt_mem_nhds (by norm_num))
  have hx := ((h1.and (h2.and (h3.and (h4.and (h5.and (h6.and h7)))))).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi 0)))
  filter_upwards [self_mem_nhdsWithin,hx] with δ hd hh
  obtain ⟨a,b,c,h,t,r,s⟩ := hh
  have hw : 0<weight N := zero_lt_one.trans_le R.wp
  have he : weight N/R.amp δ=R.mass δ := by unfold Constants.amp;field_simp
  exact ⟨hd,a.le,by linarith only [b],he,he.le.trans h.le,by linarith only [he,t],r.le,s.le⟩

end PL01.Family.Coin.Fixed.Core.Steps
