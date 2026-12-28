import Papers.MirrorCross
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

lemma line (hr : B.S B.z<1) (hc : B.S B.z<c) (hu : B.z<u)
    (ht : t∈Icc 0 B.z) : t<ray B c u t := by
  have he : 0<u := B.run.hz.trans hu
  have ss : Icc 0 B.z ⊆ B.arcSet := Icc_subset_Icc_left (neg_nonpos.mpr B.run.hz.le)
  let T := ray B c u
  have hd (t : ℝ) (ht : t∈Icc 0 B.z) : HasDerivAt T (deriv T t) t :=
    (angular_deriv (ss ht) hr (positive hr hc he (ss ht))).1.hasDerivAt
  apply sub_pos.mp
  refine backward (f:=fun s => T s-s)
    (fun s hs => ((hd s hs).sub (hasDerivAt_id' s)).continuousAt)
    (by rw [show T B.z=u from tip hr hc he];exact sub_pos.mpr hu) ?_ ht
  intro s hs h
  exact ⟨_,deriv_line (ss hs) hr hs.1 (sub_eq_zero.mp h)
    (ode (ss hs) hr hc (positive hr hc he (ss hs))), (hd s hs).sub (hasDerivAt_id' s)⟩


end PL01.Family.PG.Transfer.Seed.Mirror
