import Papers.QuartzClip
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

lemma price (ht : t∈Icc (0:ℝ) 1) (h : (path Y r t).x≤(path Y r t).B) :
    pointFee (path Y r t).x Y.row.α (path Y r t).k (lift Y r a t)≤
      (path Y r t).room Y.row ((path Y r t).paid Y.row) := by
  rcases le_total (path Y r t).τ (path Y r t).t with hq|hq
  · exact L.changed H ht h hq
  rw [Node.Good.keep hq (Reference.length H _ _ _)]
  exact (Node.Good.margin H.root).mp (L.tilt H ht hq)

lemma available (ht : t∈Icc (0:ℝ) 1) (h : (path Y r t).x≤(path Y r t).B) :
    (path Y r t).showAt Y.row (act Y r t) := by
  have h₀ : 0≤(path Y r t).t := mul_nonneg H.pos.le
    ((oldT_eq Y).trans_gt H.T).le
  apply (L.good H ht).available H.root h h₀ (Reference.length H _ _ _) (Reference.before H _ _)
  exact ((L.good H ht).free.corrected (L.ceiling H ht)
    (fun he => False.elim ((not_lt.mpr (L.raised H ht).le) he)) H.root.alpha.le
    (L.long H ht)).relax (L.price H ht h) (sub_nonneg.mp (L.positive H ht))

lemma through (hv : v∈Icc (0:ℝ) 1) (hx : ∀ t∈Icc (0:ℝ) v,loc Y r t≤Y.B^2) :
    Through Y.row (path Y r) (act Y r) v := by
  apply via_trim hv.1
  intro t ht
  have hi : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hv.2⟩
  refine ⟨flow Y r t,L.good H hi,L.available H hi ?_⟩
  change Y.e*Y.e*loc Y r t≤(Y.e*Y.B)^2
  rw [mul_pow,← sq]
  exact mul_le_mul_of_nonneg_left (hx t ht) (sq_nonneg _)
end Record
namespace Reference
variable (H : Y.Good)
include H

lemma initial (r : Bool) : act Y r 0=Y.row.d := by
  rw [act,path_zero]
  rw [Node.Good.keep (by rw [Seed.t,Seed.τ H.root];exact H.root.before.le)
    (by rw [Seed.β,Seed.l H.root];exact H.root.order),Seed.d H.root]
end Reference

end PL01.Family.TwoQuery.Slate.Motion.High
