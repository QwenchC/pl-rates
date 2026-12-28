import Papers.WeaveDue
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

def combo (a x y : ℝ) := (1-a)*x+a*y
def fuse (f X Y : ℝ → ℝ) (t : ℝ) := combo (f t) (X t) (Y t)
def ramp (ε t : ℝ) := smoothTransition (2+t/ε)
def patch (B : Seed p ℓ β L) (c ε : ℝ) :=
  fuse (ramp ε) (night B) (target B c)

lemma ramp_cont (ε : ℝ) : ContDiff ℝ 1 (ramp ε) :=
  smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 1 (fun t : ℝ => 2+t/ε))
lemma ramp_d (ε t : ℝ) : DifferentiableAt ℝ (ramp ε) t :=
  (ramp_cont ε).differentiable one_ne_zero _
lemma ramp_mono (h : 0<ε) : Monotone (ramp ε) := by
  intro x y he
  exact smoothTransition.monotone (by linarith only [div_le_div_of_nonneg_right he h.le] :
    2+x/ε≤2+y/ε)
lemma ramp_mem (ε t : ℝ) : ramp ε t∈Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
lemma ramp_start (h : 0<ε) (ht : t< -(2*ε)) : ramp ε =ᶠ[𝓝 t] fun _ => 0 := by
  filter_upwards [gt_mem_nhds ht] with s hs
  apply smoothTransition.zero_of_nonpos
  have : s/ε≤ -2 := (div_le_iff₀ h).mpr (by linarith)
  linarith
lemma ramp_end (h : 0<ε) (ht : 0≤ t) : ramp ε =ᶠ[𝓝 t] fun _ => 1 := by
  filter_upwards [lt_mem_nhds ((neg_lt_zero.mpr h).trans_le ht)] with s hs
  apply smoothTransition.one_of_one_le
  have : -1≤ s/ε := (le_div_iff₀ h).mpr (by linarith)
  linarith

lemma fuse_d (hf : DifferentiableAt ℝ f t) (hx : DifferentiableAt ℝ X t)
    (hy : DifferentiableAt ℝ Y t) :
    HasDerivAt (fuse f X Y)
      (combo (f t) (deriv X t) (deriv Y t)+deriv f t*(Y t-X t)) t := by
  convert! (((hf.hasDerivAt.const_sub 1).mul hx.hasDerivAt).add
    (hf.hasDerivAt.mul hy.hasDerivAt)) using 1
  unfold combo
  ring

lemma combo_range (hf : a∈Icc (0:ℝ) 1) (hx : b≤x) (hy : b≤y) : b≤combo a x y := by
  have h := sub_nonneg.mpr hf.2
  have h' := hf.1
  unfold combo
  linear_combination (1-a)*hx+a*hy

lemma fuse_room (hx : B.Room X c t) (hy : B.Room Y c t)
    (hf : DifferentiableAt ℝ f t) (hh : f t∈Icc (0:ℝ) 1) : B.Room (fuse f X Y) c t := by
  refine ⟨hx.mem,combo_range hh hx.pos hy.pos,combo_range hh hx.high hy.high,?_,
    hx.cp,hx.sl,hx.angle,(fuse_d hf hx.smooth hy.smooth).differentiableAt⟩
  have h := sub_nonneg.mpr hh.2
  have h' := hh.1
  unfold fuse combo
  linear_combination (1-f t)*hx.low+f t*hy.low

lemma patch_start (B : Seed p ℓ β L) (c : ℝ) (h : 0<ε) (ht : t< -(2*ε)) :
    patch B c ε =ᶠ[𝓝 t] night B := by
  filter_upwards [ramp_start h ht] with s hs
  simp [patch,fuse,combo,hs]

lemma patch_end (B : Seed p ℓ β L) (c : ℝ) (h : 0<ε) (ht : 0≤ t) :
    patch B c ε =ᶠ[𝓝 t] target B c := by
  filter_upwards [ramp_end h ht] with s hs
  simp [patch,fuse,combo,hs]

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
