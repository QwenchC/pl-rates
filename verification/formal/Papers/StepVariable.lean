import Papers.StepBracket
import Papers.RoofSharp
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

lemma scale_event {Q : ℝ → Prop} (h : ∀ᶠ δ in 𝓝[>] (0:ℝ), Q δ) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), ∃ δ : ℝ, Q δ ∧ 0<δ ∧ δ≤1/4 ∧ p=δ^2/(1+δ^2) ∧
      δ^2≤2*p ∧ 0≤δ^2-p ∧ δ^2-p≤2*p^2 := by
  obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  replace hb := mem_Ioi.mp hb
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/17 by norm_num),
    Ioo_mem_nhdsGT (show 0<b^2/2 by positivity)] with p hp ht
  obtain ⟨δ,hd,hu,he,hv,hl,hc⟩ := Oracle.Ill.Roof.parameter hp.1 hp.2.le
  have hh : δ<b := by
    have := ht.2
    nlinarith only [this,hv,hb,hd]
  exact ⟨δ,hs ⟨hd,hh⟩,hd,hu,he,hv,hl,hc⟩

lemma cube_p (hp : 0<p) (hd : 0<δ) (hu : δ≤1/4) (hl : 0≤δ^2-p)
    (hb : δ^2-p≤2*p^2) : 0≤δ^3-p^(3/2:ℝ) ∧ δ^3-p^(3/2:ℝ)≤p^2 := by
  have hs := sq_sqrt hp.le
  have hr := sqrt_nonneg p
  have hh : √p ≤ δ := by nlinarith only [hs,hr,hl,hd]
  have he : p^(3/2:ℝ)=(√p)^3 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le]
    norm_num
  rw [he]
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ hr hh _),?_⟩
  have hc : 0≤δ^2+δ*√p-(√p)^2 := by linarith only [hl,hs,mul_nonneg hd.le hr]
  have hq := mul_nonneg (sub_nonneg.mpr hh) hc
  have h₂ := mul_le_mul hu hb hl (by norm_num)
  linarith only [hq,h₂,congrArg (fun x => δ*x) hs]

end PL01.Family.Coin.Fixed.Core.Steps
