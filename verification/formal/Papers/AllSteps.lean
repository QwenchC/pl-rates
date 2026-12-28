import Papers.AngleCompare
import Papers.AnglePeak
import Papers.OuterOpt
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable (L : Frame p ℓ)

def invAmp (t x : ℝ) :=
  if x≤L.rβ 0 then x/(1-x) else if cut ℓ≤x then 1+p/(x-ℓ) else L.L0 t x

def amp (t x : ℝ) := 1/L.invAmp t x
variable {L}
namespace Join
variable (j : L.Join t)
include j

lemma cut_above : ℓ<cut ℓ :=
  (max_lt_iff.mp (j.range_bound (right_mem_Icc.mpr j.lower.1.2.le)).1).1

omit j in
lemma first_inv (L : Frame p ℓ) (t : ℝ) (h : x≤L.rβ 0) : L.invAmp t x=x/(1-x) := ite_eq_left h

lemma last_inv (h : cut ℓ≤x) : L.invAmp t x=1+p/(x-ℓ) := by
  rw [invAmp,ite_eq_right (j.lower.1.2.trans_le h).not_ge,ite_eq_left h]

lemma center (h : x∈Icc (L.rβ 0) (cut ℓ)) : L.invAmp t x=L.L0 t x := by
  unfold invAmp
  split_ifs with ha hb
  · rw [le_antisymm ha h.1,j.start]
  · rw [le_antisymm h.2 hb,j.finish]
  rfl

lemma inv_pos (hx : 0<x) : 0<L.invAmp t x := by
  by_cases h : x≤L.rβ 0
  · rw [first_inv L t h]
    exact div_pos hx (sub_pos.mpr (h.trans_lt L.radial_zero.2.1))
  by_cases g : cut ℓ≤x
  · rw [j.last_inv g]
    exact add_pos zero_lt_one (div_pos L.hp (sub_pos.mpr (j.cut_above.trans_le g)))
  have he : x∈Icc (L.rβ 0) (cut ℓ) := ⟨le_of_not_ge h,le_of_not_ge g⟩
  rw [j.center he]
  exact zero_lt_one.trans (j.middle_gt he)

lemma best_inv (hx : x∈Ioo (L.rβ 0) (cut ℓ)) (hm : L.mark t x=1/2)
    (hne : y≠x) : L.invAmp t y<L.invAmp t x := by
  rw [j.center (Ioo_subset_Icc_self hx)]
  rcases le_total y (L.rβ 0) with h|h
  · rw [first_inv L t h]
    apply lt_of_le_of_lt _ (j.peak hx hm (left_mem_Icc.mpr j.lower.1.2.le) hx.1.ne)
    have hv := L.radial_zero.2.1
    rw [j.start,div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  rcases le_total (cut ℓ) y with g|g
  · rw [j.last_inv g]
    apply lt_of_le_of_lt _ (j.peak hx hm (right_mem_Icc.mpr j.lower.1.2.le) hx.2.ne')
    rw [j.finish]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left L.hp.le
      (sub_pos.mpr j.cut_above) (sub_le_sub_right g ℓ))
  rw [j.center ⟨h,g⟩]
  exact j.peak hx hm ⟨h,g⟩ hne
end Join
end Frame
end PL01.Family.PG.Transfer
