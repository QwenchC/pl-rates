import Papers.AngleSlope
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}

lemma high_der (hx : x<1) : HasDerivAt (fun y : ℝ => y/(1-y)) (1/(1-x)^2) x := by
  convert (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_sub 1) (sub_pos.mpr hx).ne' using 1 <;> first | rfl | ring

lemma low_der (p : ℝ) (hx : ℓ<x) :
    HasDerivAt (fun y : ℝ => 1+p/(y-ℓ)) (-p/(x-ℓ)^2) x := by
  convert (((hasDerivAt_const x p).div ((hasDerivAt_id' x).sub_const ℓ)
    (sub_pos.mpr hx).ne').const_add 1) using 1 <;> first | rfl | ring

namespace Frame.Join
variable {L : Frame p ℓ} (j : L.Join t)
include j

lemma start : L.L0 t (L.rβ 0)=L.rβ 0/(1-L.rβ 0) := by
  rw [L0,j.l_eval (left_mem_Icc.mpr j.hz.le),
    eq_div_iff (sub_pos.mpr L.radial_zero.2.1).ne',mul_comm,L.inverse_zero]

lemma finish : L.L0 t (cut ℓ)=1+p/(cut ℓ-ℓ) := by
  conv_lhs => rw [← L.line_zero,L0,j.r_eval j.L_eq (left_mem_Icc.mpr j.hz.le)]
  exact L.line_zero_amp

theorem middle_strict (hx : x∈Ioo (L.rβ 0) (cut ℓ)) :
    L.L0 t x<x/(1-x) ∧ L.L0 t x<1+p/(x-ℓ) := by
  constructor
  · have h : L.rβ 0/(1-L.rβ 0)-L.L0 t (L.rβ 0)<x/(1-x)-L.L0 t x := by
      have hs : Icc (L.rβ 0) x ⊆ Icc (L.rβ 0) (cut ℓ) := Icc_subset_Icc_right hx.2.le
      apply strict_skipping (f:=fun y => y/(1-y)-L.L0 t y) (t:=L.rβ t) hx.1
      · exact (ContinuousOn.sub (fun _ hy =>
          (high_der (j.range_bound hy).2).continuousAt.continuousWithinAt) j.cL).mono hs
      intro y hy hne
      obtain ⟨d,hd,_,hu⟩ := j.slopes ⟨hy.1,hy.2.trans hx.2⟩ hne
      exact ⟨_,(high_der (j.range_bound (hs (Ioo_subset_Icc_self hy))).2).sub hd,
        sub_pos.mpr hu⟩
    rw [j.start] at h
    linarith only [h]
  have h : L.L0 t x-(1+p/(x-ℓ))<L.L0 t (cut ℓ)-(1+p/(cut ℓ-ℓ)) := by
    have hs : Icc x (cut ℓ) ⊆ Icc (L.rβ 0) (cut ℓ) := Icc_subset_Icc_left hx.1.le
    apply strict_skipping (f:=fun y => L.L0 t y-(1+p/(y-ℓ))) (t:=L.rβ t) hx.2
    · exact (j.cL.sub (fun _ hy => (low_der p (max_lt_iff.mp
        (j.range_bound hy).1).1).continuousAt.continuousWithinAt)).mono hs
    intro y hy hne
    obtain ⟨d,hd,hl,_⟩ := j.slopes ⟨hx.1.trans hy.1,hy.2⟩ hne
    exact ⟨_,hd.sub (low_der p (max_lt_iff.mp
      (j.range_bound (hs (Ioo_subset_Icc_self hy))).1).1),sub_pos.mpr hl⟩
  rw [j.finish] at h
  linarith only [h]
end Frame.Join
end PL01.Family.PG.Transfer
