import Papers.WeaveBlend
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

lemma omega_blend (p ℓ : ℝ) (hf : DifferentiableAt ℝ f t)
    (hx : DifferentiableAt ℝ X t) (hy : DifferentiableAt ℝ Y t) :
    Ω p ℓ (fuse f X Y) t=combo (f t) (Ω p ℓ X t) (Ω p ℓ Y t)+
      w t*deriv f t*(Y t-X t)+f t*(1-f t)*(Y t-X t)^2 := by
  unfold Ω
  rw [(fuse_d hf hx hy).deriv]
  unfold fuse combo
  ring

set_option maxHeartbeats 900000 in
lemma excess_blend (hx : B.Room X c t) (hy : B.Room Y c t)
    (hf : DifferentiableAt ℝ f t) :
    excess B c (fuse f X Y) t=combo (f t) (excess B c X t) (excess B c Y t)+
      w t*deriv f t*(Y t-X t)+f t*(1-f t)*(Y t-X t)^2*
      (1+B.S t*(1/(c-B.S t)+t/(B.v-t*B.S t))) := by
  unfold excess
  rw [omega_blend _ _ hf hx.smooth hy.smooth]
  unfold U Seed.back j fuse combo
  ring

def slack (B : Seed p ℓ β L) (c : ℝ) (X Y : ℝ → ℝ) (t : ℝ) :=
  B.S t^2*t*(c*t-B.v)*(Y t-X t)^2

set_option maxHeartbeats 1800000 in
lemma crest_blend (hx : B.Room X c t) (hy : B.Room Y c t)
    (hf : DifferentiableAt ℝ f t) (hh : f t∈Icc (0:ℝ) 1) :
    crest B c (fuse f X Y) t=combo (f t) (crest B c X t) (crest B c Y t)+
      B.S t*(B.v-c*t)*(B.v-t*B.S t)*(w t*deriv f t*(Y t-X t))-
        f t*(1-f t)*slack B c X Y t := by
  rw [crest_eq (fuse_room hx hy hf hh),crest_eq hx,crest_eq hy,omega_blend _ _ hf hx.smooth hy.smooth]
  unfold U fuse combo slack
  ring

lemma transition_pos (h : B.Room T c t) :
    0≤1+B.S t*(1/(c-B.S t)+t/(B.v-t*B.S t)) := by
  have hn := sub_pos.mpr h.angle
  have he : 1+B.S t*(t/(B.v-t*B.S t))=B.v/(B.v-t*B.S t) := by
    rw [← mul_div_assoc,← div_self hn.ne',← add_div]
    ring
  rw [mul_add,add_comm (B.S t*(1/(c-B.S t))),← add_assoc,he]
  exact add_nonneg (div_pos B.vp' hn).le
    (mul_nonneg h.hs (one_div_pos.mpr (sub_pos.mpr h.sl)).le)

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
