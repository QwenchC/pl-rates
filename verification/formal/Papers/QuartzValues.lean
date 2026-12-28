import Papers.QuartzTangency
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion.High
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
variable {Y : Upper.Data} {r : Bool} {a b t u v : ℝ}
namespace Record
variable (H : Y.Good) (L : Record Y r a)
include H L

lemma test (ht : t∈Icc (0:ℝ) 1) : coded Y r a 0 t :=
  L.info 0 (left_mem_Icc.mpr ((oldT_eq _).trans_gt H.T).le) t ht
lemma extend : Y.e*Y.X<19/100 := sub_pos.mp (L.test H (left_mem_Icc.mpr zero_le_one)).1

lemma geometry (ht : t∈Icc (0:ℝ) 1) (b : ℝ) : (swing Y r a b t).Good := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ := L.test H ht
  exact ⟨H.pos,H.p,H.B,H.Z,H.U,H.K,h₃,h₁,h₂⟩
lemma usual (ht : t∈Icc (0:ℝ) 1) : (fixed Y r a t).Good := L.geometry H ht _
lemma good (ht : t∈Icc (0:ℝ) 1) : (path Y r t).Good Y.row.z := (L.usual H ht).node_pos
lemma raised (ht : t∈Icc (0:ℝ) 1) : 0<lift Y r a t := mul_pos (sq_pos_of_pos H.pos) (L.usual H ht).V
lemma ceiling (ht : t∈Icc (0:ℝ) 1) : lift Y r a t≤1/Y.row.z := by
  have h := (L.test H ht).2.2.2.2.2.1
  rw [le_div_iff₀ H.ez]
  change Y.e^2*(fixed Y r a t).V*(Y.e^2*Y.Z)≤1
  linarith
lemma long (ht : t∈Icc (0:ℝ) 1) : Y.row.α≤cornerLength (path Y r t).k (lift Y r a t) := by
  have h := (L.test H ht).2.2.2.2.1
  have hh := (L.usual H ht).outer
  change Y.e*Y.U≤cornerLength (fixed Y r a t).node.k (fixed Y r a t).row.s
  rw [hh]
  change Y.e*Y.U≤(fixed Y r a t).L0/Y.e
  rw [le_div_iff₀ H.pos]
  linarith
lemma positive (ht : t∈Icc (0:ℝ) 1) :
    0≤(path Y r t).balance Y.row (lift Y r a t) := by
  have he := (L.test H ht).2.2.2.2.2.2.1
  rw [Reference.loss H (L.usual H ht) (L.series t ht)]
  exact mul_nonneg (mul_pos (pow_pos H.pos _) H.Z).le (he (L.value_start H) (L.value_zero H))
lemma tilt (ht : t∈Icc (0:ℝ) 1) (hq : (path Y r t).t≤(path Y r t).τ) :
    0≤(path Y r t).margin Y.row (lift Y r a t) := by
  have he := (L.test H ht).2.2.2.2.2.2.2.1
  have hw : Y.e*oldT Y≤(fixed Y r a t).tau := hq.trans_eq (L.usual H ht).phase
  have hb := he.resolve_left (not_lt.mpr (sub_nonneg.mpr hw))
  have hs : 0≤profit Y r a 0 := by rw [profit,fixed_zero,sub_self]
  change 0≤(point Y r (oldT Y) t).margin Y.row (lift Y r a t)
  rw [Reference.transfer H (L.usual H ht) (L.small t ht) L.extra]
  exact mul_nonneg (pow_pos H.pos _).le (hb hs (L.profit_zero H))
end Record

end PL01.Family.TwoQuery.Slate.Motion.High
