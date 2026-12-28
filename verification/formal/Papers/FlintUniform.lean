import Papers.FlintWindow
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}
variable {K₀ : Couple N p.val} {T : Tail K₀}

namespace Window
variable (W : Window T q δ L)
include W

lemma lp : 0<L := lt_of_lt_of_le one_pos W.big
lemma dt : 0<δ := W.pt.price.pos
lemma lt : p<q := by have := W.nextIndex;change p.val<q.val;omega
omit W in
lemma qn : q.val≤N := Nat.le_of_lt_succ q.isLt
lemma pi : p∈group N p.val := by rw [group_eq W.nextIndex];exact Finset.mem_insert_self _ _
lemma qi : q∈group N p.val := by rw [group_eq W.nextIndex];simp
lemma earn_pos : 0<earn (K₀.block δ) := W.pt.earn_pos
lemma row_pos : 0<(K₀.row δ).t := W.pt.price.tp
lemma one_pos (j : Ix N) (h : j∈group N p.val) : 0<weights K₀ δ j :=
  W.arc.good.dir _ h
lemma one_small (j : Ix N) (h : j∈group N p.val) : 1/L≤weights K₀ δ j :=
  (div_le_iff₀' W.lp).mpr (W.weight j h)

lemma dil (hx : x∈Set.Icc (0:ℝ) (T.span δ)) :
    dilation (K₀.mat δ) δ (group N p.val) (T.start δ).t x≤1 := by
  obtain ⟨_,hr,_⟩ := W.arc.origin
  have ht := (hr.tp W.dt).le
  have hd := W.dt.le
  have hs := W.arc.good.s x hx
  unfold dilation rot bend
  rw [one_mul]
  apply le_trans (add_le_of_nonpos_right _) (cos_le_one _)
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht)) hs

lemma intensity (hx : x∈Set.Icc (0:ℝ) (T.span δ)) :
    δ/L≤Saddle.price (K₀.mat δ) δ (group N p.val) (T.start δ) x := by
  have ht := W.arc.good.axis
  have hd := W.arc.good.scale x hx
  obtain ⟨_,h,_⟩ := W.arc.origin
  have hv := one_div_pos.mpr (sqrt_pos.mpr h.mass_pos)
  change 0<Saddle.speed (K₀.mat δ) at hv
  have hh : 1/L≤(T.start δ).L :=
    (one_div_le_one_div_of_le hv W.speed).trans (h.intensity W.dt)
  have hw : Saddle.denom (K₀.mat δ) (group N p.val) (T.start δ).t≤1 :=
    sub_le_self _ (mul_nonneg ht.wt.le (sq_nonneg _))
  have hr := (mul_le_of_le_one_left (sq_nonneg _) hw).trans (pow_le_one₀ hd.le (W.dil hx))
  rw [Saddle.price]
  apply le_trans _ (le_div_self (mul_nonneg W.dt.le h.positive.le)
    (mul_pos ht.dn (sq_pos_of_pos hd)) hr)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hh W.dt.le
end Window

end PL01.Family.Coin.Fixed.Core.Star.Fair
