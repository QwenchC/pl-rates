import Papers.MirrorFront
import Papers.MirrorLeft
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

lemma split_end (hl : -1≤ℓ) (hu : ℓ<1)
    (hv : 0<v) (hx : x∈Icc 0 z) (hz : z^2≤1)
    (ha : 0≤α) (h0 : α*(1+z^2)+2*z*v≤c*(1+z*v))
    (h1 : α*(1+z^2)+z*v≤c) (hc : c≤1) :
    (1+x^2)*((1-ℓ*z^2)*α*(1+x*v)+(1-ℓ)*(z-x)*v)≤
      (1+z*v)*(c-x*v)*(1-ℓ*x^2) := by
  have he := mul_nonneg (mul_nonneg hx.1 hv.le)
    (sub_nonneg.mpr (h1.trans hc))
  have hf : (1+z^2)*α*(1+x*v)+2*(z-x)*v≤(1+z*v)*(c-x*v) := by
    linarith only [h0,he]
  have hh := pow_le_pow_left₀ hx.1 hx.2 2
  have h2 := hx.1
  have h3 := hx.1.trans hx.2
  have hg : (1+x^2)*((1-z^2)*α*(1+x*v))≤(1+z*v)*(c-x*v)*(1-x^2) := by
    calc
      _ ≤ (1+z^2)*((1-x^2)*α*(1+z*v)) := by
        have := sub_nonneg.mpr hz
        have := sub_nonneg.mpr (hh.trans hz)
        gcongr
        all_goals linarith only [hx.2,hh]
      _ = (1+z*v)*(α*(1+z^2))*(1-x^2) := by ring
      _ ≤ _ := by
        have := sub_nonneg.mpr (hh.trans hz)
        gcongr
        linarith only [h1,mul_le_mul_of_nonneg_right hx.2 hv.le]
  have hn := mul_le_mul_of_nonneg_left hf (show 0≤(1-ℓ)*(1+x^2) by
    have := sub_pos.mpr hu;positivity)
  have hp := mul_le_mul_of_nonneg_left hg (show 0≤1+ℓ by linarith)
  linarith only [hn,hp]

end PL01.Family.PG.Transfer.Seed.Mirror
