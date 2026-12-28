import Papers.ContactCover
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

namespace Seed
variable (B : Seed p ℓ β L)

variable {i j : ℤ}

def path (t : ℝ) : Node :=
  if 0<t then B.positive t else if t<0 then (B.positive (-t)).scale (-1) (-1) else Node.origin

lemma path_pos (ht : 0<t) : B.path t=B.positive t := ite_eq_left ht
lemma path_zero : B.path 0=Node.origin := by simp [path]
lemma path_neg (ht : t<0) : B.path t=(B.positive (-t)).scale (-1) (-1) := by
  rw [path,ite_eq_right ht.not_gt,ite_eq_left ht]
lemma reflect (t : ℝ) : B.path (-t)=(B.path t).scale (-1) (-1) := by
  rcases lt_trichotomy t 0 with h|e|h
  · rw [B.path_pos (neg_pos.mpr h),B.path_neg h,Node.mul,show (-1:ℝ)*(-1)=1 by norm_num,Node.at_one]
  · subst t
    ext <;> simp [B.path_zero,Node.scale,Node.origin]
  rw [B.path_neg (neg_lt_zero.mpr h),neg_neg,B.path_pos h]

lemma on_step (h : t∈Icc (B.step i) (B.step (i+1))) :
    B.path t=(B.tile (t/L^i)).scale (L^i) (alt i) := by
  rw [B.path_pos ((B.step_pos i).trans_le h.1),B.represent h]

lemma tile_path (ht : t∈Icc B.A (L*B.A)) : B.path t=B.tile t := by
  have h : t∈Icc (B.step 0) (B.step (0+1)) := by simpa [step] using ht
  rw [B.on_step h,zpow_zero,div_one,alt,zpow_zero,Node.at_one]

lemma at_start : B.path B.A=B.arc (-B.z) := by
  rw [B.tile_path (left_mem_Icc.mpr (B.ordered.le.trans B.space)),B.tile_first]

lemma up (i : ℤ) : B.step (i+1)=L*B.step i := by rw [B.next,step,mul_left_comm]

lemma grow (ht : 0<t) : B.path (L*t)=(B.path t).scale L (-1) := by
  obtain ⟨i,h⟩ := B.cover ht
  have hh : L*t∈Icc (B.step (i+1)) (B.step (i+1+1)) := by
    rw [B.up (i+1),B.up i]
    rw [B.up i] at h
    exact ⟨mul_le_mul_of_nonneg_left h.1 B.lp.le,mul_le_mul_of_nonneg_left h.2.le B.lp.le⟩
  rw [B.on_step hh,B.on_step (Ico_subset_Icc_self h),Node.mul,
    zpow_add₀ B.lp.ne',zpow_one,mul_comm (L^i) L,mul_div_mul_left _ _ B.lp.ne',alt_succ,neg_one_mul]

lemma shrink (t : ℝ) : B.path (L⁻¹*t)=(B.path t).scale L⁻¹ (-1) := by
  have aux (s : ℝ) (hs : 0<s) : B.path (L⁻¹*s)=(B.path s).scale L⁻¹ (-1) := by
    have h := B.grow (mul_pos (inv_pos.mpr B.lp) hs)
    rw [mul_inv_cancel_left₀ B.lp.ne'] at h
    rw [h,Node.mul,inv_mul_cancel₀ B.lp.ne',show (-1:ℝ)*(-1)=1 by norm_num,Node.at_one]
  rcases lt_trichotomy t 0 with h|e|h
  · have h' := aux (-t) (neg_pos.mpr h)
    rw [mul_neg,B.reflect t,Node.mul] at h'
    rw [← neg_neg (L⁻¹*t),B.reflect,h',Node.mul]
    ring_nf
  · subst t
    ext <;> simp [B.path_zero,Node.scale,Node.origin]
  exact aux t h
end Seed
end PL01.Family.PG.Transfer
