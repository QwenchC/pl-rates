import Papers.MirrorMass
import Papers.MirrorBarrier
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

lemma no_zero (ht : t∈B.arcSet) (hr : B.S B.z<1) (hc : B.S B.z<c)
    (hz : base B c b t=0) : t*base B c b t-top B c b t-
      mass B c t*(B.v+c*t-2*t*B.S t)<0 := by
  have h := (room ht hr)
  have hg := mul_pos (sub_pos.mpr ((B.run.s_max ht).trans_lt hc)) B.vp'
  have hh := mul_nonneg h.hs (sub_pos.mpr h.angle).le
  have hi : 0<c*B.v-t*B.S t^2 := by linarith only [hg,hh]
  have h1 := combine B (B.s_pos.trans hc) b t
  rw [hz] at h1 ⊢
  by_contra! ht'
  linarith only [mul_pos (mass_pos ht hr hc) hi,mul_nonneg h.hs ht',h1]

lemma positive (hr : B.S B.z<1) (hc : B.S B.z<c) (hu : 0<u) (ht : t∈B.arcSet) :
    0<base B c (constant B c u) t :=
  backward (f:=base B c (constant B c u))
    (fun _ ht => (dbase ht hr c _).continuousAt) (end_pos hr hc hu)
    (fun _ ht he => ⟨_,div_neg_of_neg_of_pos (no_zero ht hr hc he) (room ht hr).hw,
      dbase ht hr c _⟩) ht

lemma tip (hr : B.S B.z<1) (hc : B.S B.z<c) (hu : 0<u) :
    ray B c u B.z=u :=
  final_eq hr hc hu (end_pos hr hc hu)

end PL01.Family.PG.Transfer.Seed.Mirror
