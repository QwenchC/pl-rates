import Papers.StraightLaw
import Papers.Threshold
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p t z : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable {L : Frame p ℓ}

namespace Join
variable (j : L.Join t)
include j

lemma closed : L.Spot t := j.spot ⟨j.hz.le,le_rfl⟩
lemma r : L.rad t=0 := j.closed.rad_eq j.eq
lemma s : L.o t=t^2 := j.closed.o_eq j.eq

lemma β_rad : L.rβ t=(1+ℓ*t^2)/(1+t^2) := by
  simp only [rβ,d,den,j.r,mul_zero,zero_add,add_zero]
  field_simp
  ring

lemma β_line : L.sβ t=(1+ℓ*t^2)/(1+t^2) := by rw [Spot.beta_eq,j.s]
lemma β_eq : L.rβ t=L.sβ t := j.β_rad.trans j.β_line.symm
lemma L_rad : L.rL t=L.diag t := by simp [rL,j.r]
lemma L_line : L.sL t=L.diag t := by
  have h := j.eq
  have he := sub_pos.mpr L.lt
  rw [delta] at h
  have eq : (1+t^2)/(1-ℓ)=t^2*L.G t := (div_eq_iff he.ne').mpr (by linarith only [h])
  simp [sL,j.s,eq]
lemma L_eq : L.rL t=L.sL t := j.L_rad.trans j.L_line.symm
lemma y_eq : yR p ℓ t=L.yS t := by
  have h := j.hz
  have he := sub_pos.mpr L.gap
  rw [yR,yS,j.s]
  field_simp

lemma line_decreasing : StrictAntiOn L.sβ (Icc (0:ℝ) t) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun _ h =>
    (j.spot h).bs_cont.continuousWithinAt) ?_
  rw [interior_Icc]
  intro v hv
  have D := j.spot (Ioo_subset_Icc_self hv)
  rw [(D.bs_der hv.1).deriv]
  exact D.bs_neg hv.1

lemma ratio_falls : StrictAntiOn (fun z => L.o z/z) (Ioc (0:ℝ) t) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (fun z h => ((j.spot (Ioc_subset_Icc_self h)).o_cont.div continuousAt_id h.1.ne').continuousWithinAt)
    ?_
  rw [interior_Ioc]
  intro v hv
  have D := j.spot (Ioo_subset_Icc_self hv)
  change deriv (L.o / fun t => t) v < 0
  rw [((D.o_der hv.1).div (hasDerivAt_id' v) hv.1.ne').deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hv.1)
  linarith only [D.slow hv.1]
end Join

lemma Spot.s_hiL (D : L.Spot z) (hz : 0<z) : 1<L.sL z := by
  rw [sL]
  apply lt_add_of_lt_of_nonneg (L.signs hz D.hu).1
  apply mul_nonneg L.hp.le
  rw [sub_nonneg,le_div_iff₀ (sub_pos.mpr L.lt)]
  linarith only [D.o_ge,D.mass]

lemma line_zero (L : Frame p ℓ) : L.sβ 0=cut ℓ := by
  have hs := Spot.straight L 0
  rw [line,w,L.initial.1] at hs
  have h := cut_spec (β:=L.sβ 0) L.lt.le
  have hh := h.2.2.2.2
  have ho : 0<1+L.o 0 := Spot.op L 0
  have hz : (L.sβ 0-ℓ)*(2*L.sβ 0-1)-(1-L.sβ 0)=0 := by
    rw [Spot.beta_eq]
    field_simp
    linarith only [hs,congrArg (fun x => ℓ*x) hs]
  have hp := L.join_zero.upper_step
  have ht : 0<2*L.sβ 0+√(1+(1-ℓ)^2)-ℓ := by linarith [sqrt_nonneg (1+(1-ℓ)^2)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hh.symm.trans hz)).resolve_right ht.ne')
end Frame
end PL01.Family.PG.Transfer
