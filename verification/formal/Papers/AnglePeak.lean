import Papers.AngleSlope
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

lemma growing (hm : L.mark t y≤1/2)
    (hx : L.rβ 0 ≤ x) (hy : y≤cut ℓ) (hxy : x<y) : L.L0 t x<L.L0 t y := by
  have hs := Icc_subset_Icc hx hy
  apply strict_skipping (t:=L.rβ t) hxy (j.cL.mono hs)
  intro z hz hne
  obtain ⟨d,hd,h,_⟩ := j.peak_deriv ⟨hx.trans_lt hz.1,hz.2.trans_le hy⟩ hne
  exact ⟨d,hd,h ((j.strict (hs (Ioo_subset_Icc_self hz))
    (hs (right_mem_Icc.mpr hxy.le)) hz.2).trans_le hm)⟩

lemma falling (hm : 1/2≤L.mark t x)
    (hx : L.rβ 0 ≤ x) (hy : y≤cut ℓ) (hxy : x<y) : L.L0 t y<L.L0 t x := by
  have hs := Icc_subset_Icc hx hy
  apply neg_lt_neg_iff.mp
  apply strict_skipping (f:=fun z => -L.L0 t z) (t:=L.rβ t) hxy (j.cL.neg.mono hs)
  intro z hz hne
  obtain ⟨d,hd,_,h⟩ := j.peak_deriv ⟨hx.trans_lt hz.1,hz.2.trans_le hy⟩ hne
  exact ⟨-d,hd.neg,neg_pos.mpr (h (hm.trans_lt (j.strict (hs (left_mem_Icc.mpr hxy.le))
    (hs (Ioo_subset_Icc_self hz)) hz.1)))⟩

lemma peak (hx : x∈Ioo (L.rβ 0) (cut ℓ)) (hm : L.mark t x=1/2)
    (hy : y∈Icc (L.rβ 0) (cut ℓ)) (hne : y≠x) : L.L0 t y<L.L0 t x := by
  rcases hne.lt_or_gt with h|h
  · exact j.growing hm.le hy.1 hx.2.le h
  exact j.falling hm.ge hx.1.le hy.2 h

lemma middle_gt (hx : x∈Icc (L.rβ 0) (cut ℓ)) : 1<L.L0 t x := by
  rcases le_total x (L.rβ t) with h|h
  · obtain ⟨z,hz,rfl⟩ := j.rr.onto _ ⟨hx.1,h⟩
    rw [L0,j.l_eval hz]
    rcases hz.1.eq_or_lt with e|u
    · rw [← e]
      exact L.rad_zero_strict
    exact (j.spot hz).rad_hi u
  obtain ⟨z,hz,rfl⟩ := j.sr.onto _ ⟨h,hx.2⟩
  rw [L0,j.r_eval j.L_eq hz]
  rcases hz.1.eq_or_lt with e|u
  · rw [← e,L.line_zero_amp]
    exact lt_add_of_pos_right _ (div_pos L.hp (sub_pos.mpr (max_lt_iff.mp (j.range_bound
      (right_mem_Icc.mpr j.lower.1.2.le)).1).1))
  exact (j.spot hz).s_hiL u
end Join
end Frame
end PL01.Family.PG.Transfer
