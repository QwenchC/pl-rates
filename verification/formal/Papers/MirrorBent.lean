import Papers.MirrorEndpoints
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

lemma criterion (hc : c≤1)
    (h0 : B.S (-B.z)*(1+B.z^2)+2*B.z*B.v≤c*(1+B.z*B.v))
    (h1 : B.S (-B.z)*(1+B.z^2)+B.z*B.v≤c) :
    BackTest B c := by
  intro t ht
  have hp := B.run.hz
  have hv := B.vp'
  have hx := split_end B.run.hl B.run.lt hv
    (show -t∈Icc 0 B.z from ⟨neg_nonneg.mpr ht.2,by linarith only [ht.1]⟩)
    (by nlinarith only [hp,B.run.ht]) (B.run.nn _ B.first_mem).1 h0 h1 hc
  have nn := npos B.run.lt (B.run.inside_arc
    ((Icc_subset_Icc_right B.run.hz.le) ht))
  have hb : (1+B.z*B.v)*(1-β+t*((β-ℓ)*B.v))=
      (1-ℓ*B.z^2)*B.S (-B.z)*(1+ -t*B.v)+(1-ℓ)*(B.z- -t)*B.v := by
    have h := B.first
    have hh := B.second
    rw [Q] at h
    rw [P] at hh
    linear_combination -(1-t*B.v)*(h-B.z*hh)
  have hn : 0<1+B.z*B.v := by positivity
  have hh := mul_le_mul_of_nonneg_left (before (B:=B) ht)
    (show 0≤(1+B.z*B.v)*(1+t^2) by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos hn nn)
  rw [n] at hh ⊢
  linarith only [hh,hx,congrArg (fun y => (1+t^2)*y) hb]

lemma straight_test (D : B.Straight) : BackTest B 1 := by
  have hv : B.z*B.v≤1 := by
    rw [← D.stopY]
    nlinarith only [D.stopX,mul_le_of_le_one_left B.s_pos.le
      (show B.z^2≤1 by nlinarith only [B.run.hz,B.run.ht])]
  apply criterion le_rfl <;> rw [D.zero] <;> linarith only [hv]

end PL01.Family.PG.Transfer.Seed.Mirror
