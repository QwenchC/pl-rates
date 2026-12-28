import Papers.MyrtleMargin
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {P : Sample Y} {s t u v : ℝ}
namespace Sample.Proper
variable (H : Y.Good) (M : P.Proper)
include M

include H
omit H M in
lemma rpos (off : Bool) : 0<(Y.row off).R := reach_pos one_pos _
omit M in
lemma rsq : (Y.row off).R^2=Y.R2 := (H.frame off).Rsq
omit M in
lemma charge (P : Sample Y) (off : Bool) :
    P.discount=refund (Pattern.width P.node.k) (Y.row off).R := by
  have hr : √(Raw.R2 Y)=(Y.row off).R := by
    rw [Raw.R_eq,← rsq H (off:=off),Real.sqrt_sq (rpos off).le]
  have hp := width_pos P.node.k
  simp only [Sample.discount,hr,W,refund]
  field_simp
  ring
omit M in
lemma rest (P : Sample Y) (off : Bool) :
    P.rest=Y.R2/2-Y.q-Y.z*sag (Pattern.width P.node.k) (1/Y.z) 0-
      (Y.R2-(Pattern.width P.node.k)^2)/2-Y.z*refund (Pattern.width P.node.k) (Y.row off).R := by
  rw [Sample.rest,W,charge H P off,Raw.R_eq,Raw.q_eq H,compressed_sag (width_pos _) (by simp)]
  ring
omit H M in
lemma height (P : Sample Y) : P.lower=trimHeight Y.alpha P.node.k := by
  rw [Sample.lower,Raw.alpha_eq,k,trimHeight,sq,sq]
omit M in
lemma extra (P : Sample Y) :
    P.extra=Y.R2/2-Y.q-Y.z*sag (Pattern.width P.node.k) (1/Y.z) (trimHeight Y.alpha P.node.k) := by
  have hv := wt P
  have hn : 0≤P.lower := sqrt_nonneg _
  have hz := H.z
  rw [Sample.extra,compressed_sag hv (by positivity),W,height,Raw.R_eq,Raw.q_eq H]
  ring
lemma cut (off : Bool) (hp : Y.q≤Y.R2/2)
    (he : P.k≤Y.alpha) (hh : 0<P.rest ∨ (0<1/Y.z-P.lower ∧ 0<P.extra)) :
    bill Y.z (Pattern.width P.node.k) (Y.row off).R≤Y.R2/2-Y.q := by
  rw [k] at he
  apply cap_bound H.z (by rw [← k];exact M.kt.le) he (sub_nonneg.mpr hp)
  rw [rest H P off,extra H] at hh
  rw [show (Pattern.reach 1 Y.alpha)^2=Y.R2 from rsq H (off:=off)]
  rcases hh with hh|hh
  · right
    change _+_+Y.z*refund _ (Y.row off).R≤_
    linarith
  · left;linarith [hh.2]
end Sample.Proper

end PL01.Family.TwoQuery.Slate.Motion
