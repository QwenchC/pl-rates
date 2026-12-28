import Papers.MyrtleWay
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {M : Way} {c a t s : ℝ} {b : Bool}
namespace Way

lemma regular (M : Way) (Y : Alpha.Data) (r : ℝ) :
    LocalParam.Regular (M.step Y) r := by
  have hd : DifferentiableAt ℝ (M.dist Y) r := by
    unfold dist
    cases M.tap <;> simp only <;> fun_prop
  have hj : DifferentiableAt ℝ (M.jump Y) r := by
    unfold jump
    cases M.fixed <;> cases M.tap <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
  cases he : M.bend <;> constructor <;> simp only [step,he] <;> fun_prop

lemma linked (M : Way) (H : Y.Good) (off : Bool) : Linked off (M.row Y) :=
  LocalParam.link H (M.anchor Y) (M.regular Y 0) off
lemma origin_eq (M : Way) (H : Y.Good) (off : Bool) : M.path Y 0=origin (Y.row off) :=
  (M.linked H off).along.root
lemma zero (M : Way) (H : Y.Good) (T : (Y.row off).Root) : M.act Y 0=Y.d := by
  rw [act,M.origin_eq H off]
  exact Seed.d (X:=Y.row off) T

lemma diff (M : Way) (Y : Alpha.Data) (a : ℝ) : DifferentiableAt ℝ (M.lift Y a) 0 := by
  have hd : DifferentiableAt ℝ (M.dist Y) 0 := by
    have he : M.dist Y=fun t => M.shift Y*t := funext (M.dist_eq _)
    rw [he];fun_prop
  unfold lift
  cases he : M.bend <;> cases hf : M.coeff <;> dsimp only <;> fun_prop
lemma start (hb : M.bend=none) (Y : Alpha.Data) (a : ℝ) : M.lift Y a 0=Y.s := by
  cases hf : M.coeff <;> simp [lift,hb,hf,M.dist_eq]
lemma derivative (hb : M.bend=none) (Y : Alpha.Data) (a : ℝ) :
    HasDerivAt (M.lift Y a) (M.shift Y*a) 0 := by
  have h : HasDerivAt (M.dist Y) (M.shift Y) 0 := by
    rw [show M.dist Y=fun t => M.shift Y*t from funext (M.dist_eq _)]
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul (M.shift Y)
  have h₀ : M.dist Y 0=0 := by rw [dist_eq,mul_zero]
  have hd := (h.const_mul a).const_add Y.s
  unfold lift
  rw [hb]
  cases hf : M.coeff with
  | none =>
    rw [mul_comm]
    exact hd
  | some c =>
    rw [mul_comm]
    simpa only [h₀,zero_mul,mul_zero,add_zero] using! hd.add ((h.mul h).const_mul c)
end Way

end PL01.Family.TwoQuery.Slate.Motion
