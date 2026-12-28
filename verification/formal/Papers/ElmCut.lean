import Papers.ElmFrameMid
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
namespace Alpha.Data.Good
variable {Y : Data} (H : Y.Good)
include H

lemma L_start (hs : Y.s=0) : Y.L=Y.k := by
  apply (sq_eq_sq₀ H.L0.le H.k.le).mp
  rw [H.L_eq,hs];ring
lemma Rlarge : (Y.row false).V<(Y.row false).R := by
  have R := H.frame false
  apply R.east.run.order.trans_lt
  apply (sq_lt_sq₀ (reach_pos H.b _).le (reach_pos one_pos _).le).mp
  change (Y.row false).r^2<(Y.row false).R^2
  rw [R.rsq,R.Rsq,R.total]
  exact lt_add_of_pos_right _ (mul_pos (mul_pos two_pos R.pos) H.S)
lemma cap_sq (ha : Y.k≤Y.alpha) : Y.κ^2=Y.alpha^2-Y.k^2 :=
  sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ H.k.le ha _))
lemma cap_end (ha : Y.k≤Y.alpha) : Pattern.reach Y.W Y.κ=(Y.row false).R := by
  have hp := H.W
  apply reach_eq hp (reach_pos one_pos _)
  rw [H.left,H.cap_sq ha,reach_sq one_pos,one_div_one_div]
  norm_num [row]
lemma cap_lt (ha : Y.k≤Y.alpha) : Y.κ<1/Y.z := by
  by_contra! hn
  have he := reach_anti H.W (one_div_pos.mpr H.z).le hn
  rw [H.cap_end ha] at he
  exact (not_lt.mpr he) H.Rlarge

lemma leave_full (h : Y.alpha≤Y.L) : (Y.row false).Leave := ⟨H.s,H.head,H.L_eq,h⟩
lemma leave_short (h : Y.k≤Y.alpha) : (Y.row true).Leave :=
  ⟨sqrt_nonneg _,H.cap_lt h,by
    change Y.alpha^2=Y.k^2+Y.κ^2
    rw [H.cap_sq h];ring,le_rfl⟩
lemma mass (off : Bool) : (Y.row off).Mass := by
  refine ⟨?_,rfl,le_rfl,?_,Or.inl rfl,?_,?_⟩
  · cases off
    · exact Or.inr rfl
    · exact Or.inl ⟨rfl,rfl⟩
  · exact (sub_eq_zero.mpr H.jump_clear.symm).symm
  · cases off <;> simp [row,inv,g]
  cases off
  · simp [row,qU,g,(div_pos H.y H.k).ne']
  simp [row,qU,g]
lemma invpos (off : Bool) : 0<Y.inv off := by
  cases off
  · exact add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg (div_pos H.y H.k).le H.s)
      H.z.le) (div_pos H.gamma H.C)
  simpa [inv,g] using div_pos H.gamma H.C

end Alpha.Data.Good

end PL01.Family.TwoQuery.Slate
