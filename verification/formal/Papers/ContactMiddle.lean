import Papers.ContactLine
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable {L : Frame p ℓ}
namespace Join
variable (j : L.Join t)
include j

theorem seed (hx : x∈Ioo (L.rβ 0) (cut ℓ)) : Nonempty (Seed p ℓ x (L.invAmp t x)) := by
  rw [j.center (Ioo_subset_Icc_self hx)]
  rcases le_total x (L.rβ t) with h|h
  · obtain ⟨z,hz,rfl⟩ := j.rr.onto _ ⟨hx.1.le,h⟩
    rw [L0,j.l_eval hz]
    exact (j.spot hz).radial_seed (hz.1.lt_of_ne (by intro e;exact hx.1.ne (congrArg L.rβ e)))
  obtain ⟨z,hz,rfl⟩ := j.sr.onto _ ⟨h,hx.2.le⟩
  rw [L0,j.r_eval j.L_eq hz]
  exact (j.spot hz).line_seed (hz.1.lt_of_ne (by intro e;rw [← e,line_zero] at hx;exact lt_irrefl _ hx.2))
end Join
end Frame
end PL01.Family.PG.Transfer
