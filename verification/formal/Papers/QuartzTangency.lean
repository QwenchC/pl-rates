import Papers.QuartzLocal
import Papers.QuartzReadUR
import Papers.QuartzReadUL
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

omit H in
lemma early : (start Y).Series := by
  have he := L.series 0 (left_mem_Icc.mpr zero_le_one)
  rwa [fixed_zero] at he

lemma matched : Chosen (fun u t => (path Y r t).balance Y.row (lift Y r u t)) a := by
  have hp : 0<Y.e^5*Y.Z := mul_pos (pow_pos H.pos _) H.Z
  apply L.lock.scale (one_div_pos.mpr hp).ne'
  intro u
  filter_upwards [Reference.near H r u,Reference.series_near H L.early r u] with t ht hs
  rw [Reference.loss H ht hs,one_div,inv_mul_cancel_left₀ hp.ne']

lemma physical :
    HasDerivAt (fun t => (path Y r t).margin Y.row (lift Y r a t)) 0 0 ∧
    HasDerivAt (fun t => (path Y r t).balance Y.row (lift Y r a t)) 0 0 :=
  (Reference.linked H r).both H.root rfl (Reference.not_zero H)
    (lift_zero Y r) (dLift Y r) (L.matched H)

lemma profit_zero : HasDerivAt (profit Y r a) 0 0 := by
  have he := (L.physical H).1.div_const (Y.e^4)
  rw [zero_div] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [Reference.near H r a,Reference.small_near H L.extra r a] with t hg hs
  change profit Y r a t=(point Y r (oldT Y) t).margin Y.row (lift Y r a t)/Y.e^4
  rw [Reference.transfer H hg hs L.extra,mul_div_cancel_left₀ _ (pow_ne_zero _ H.pos.ne')]
  rfl
lemma value_zero : HasDerivAt (value Y r a) 0 0 := by
  have hp : 0<Y.e^5*Y.Z := mul_pos (pow_pos H.pos _) H.Z
  have he := (L.physical H).2.div_const (Y.e^5*Y.Z)
  rw [zero_div] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [Reference.near H r a,Reference.series_near H L.early r a] with t hg hs
  rw [Reference.loss H hg hs,mul_div_cancel_left₀ _ hp.ne']

lemma value_start : 0≤value Y r a 0 := by
  have h := (Reference.linked H r).start H.root (s:=lift Y r a) (lift_zero Y r a)
  rw [Reference.loss H (Reference.near H r a).self_of_nhds (L.series 0 (by simp))] at h
  exact nonneg_of_mul_nonneg_right h (mul_pos (pow_pos H.pos _) H.Z)
end Record

end PL01.Family.TwoQuery.Slate.Motion.High
