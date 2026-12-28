import Papers.QuartzValues
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion.High
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
variable {Y : Upper.Data} {r : Bool} {a b t u v : ℝ}

namespace Reference
variable (H : Y.Good)
include H
lemma slope_bound : Y.K<1/Y.row.z := by
  have ht : Y.K*(Y.e*Y.e)<1/Y.Z := sub_pos.mp H.tail
  rw [lt_div_iff₀ H.Z] at ht
  rw [lt_div_iff₀ H.ez]
  change Y.K*(Y.e^2*Y.Z)<1
  linarith
lemma length (r : Bool) (t b : ℝ) :
    (point Y r b t).β≤(point Y r b t).l Y.row.z :=
  (slope_bound H).le.trans (lengthT_ge H.ez _)

lemma advance (hb : Y.e*b=(path Y r t).τ)
    (hq : (path Y r t).τ≤(path Y r t).t) :
    (point Y r b t).J₀ Y.row.z=(path Y r t).trimmed Y.row.z := by
  let P := path Y r t
  have h₀ : P.β≤lengthT Y.row.z P.τ := (slope_bound H).le.trans (lengthT_ge H.ez _)
  change j₀ P.o (P.w Y.row.z) P.τ (Y.e*b) P.b (lengthT Y.row.z (Y.e*b)) P.β=
    clipped Y.row.z P.b P.o (P.w Y.row.z) P.τ P.t P.β
  rw [hb]
  simp only [clipped,min_eq_right hq,min_eq_left h₀,P]

lemma d_advance (hb : Y.e*b=(path Y r t).τ)
    (hq : (path Y r t).τ≤(path Y r t).t) :
    (point Y r b t).d Y.row=(path Y r t).paid Y.row := by
  rw [Node.d,Node.paid,advance H hb hq];rfl
end Reference
namespace Record
variable (H : Y.Good) (L : Record Y r a)
include H L

lemma changed (ht : t∈Icc (0:ℝ) 1) (h : (path Y r t).x≤(path Y r t).B)
    (hq : (path Y r t).τ≤(path Y r t).t) :
    pointFee (path Y r t).x Y.row.α (path Y r t).k (lift Y r a t)≤
      (path Y r t).room Y.row ((path Y r t).paid Y.row) := by
  let b := (path Y r t).τ/Y.e
  have hb : b∈Icc (0:ℝ) (oldT Y) :=
    ⟨div_nonneg ((L.good H ht).side_of h).head H.pos.le,
     (div_le_iff₀ H.pos).mpr ((mul_comm Y.e (oldT Y)) ▸ hq)⟩
  have he := (L.info b hb t ht).2.2.2.2.2.2.2.2
  have hz : (fixed Y r a t).tau≤Y.e*oldT Y := (L.usual H ht).phase.symm.trans_le hq
  have hp := he.resolve_left (not_lt.mpr (sub_nonpos.mpr hz))
  have hs : (swing Y r a b t).Small := ⟨(L.small t ht).alpha,(L.small t ht).tilt⟩
  have hi := Reference.transfer H (L.geometry H ht b) hs L.extra
  have hm := (Node.Good.margin H.root).mp (hi.symm ▸
    mul_nonneg (pow_pos H.pos 4).le hp.le : 0≤(point Y r b t).margin Y.row (lift Y r a t))
  rw [Reference.d_advance H (mul_div_cancel₀ _ H.pos.ne') hq] at hm
  exact hm
end Record

end PL01.Family.TwoQuery.Slate.Motion.High
