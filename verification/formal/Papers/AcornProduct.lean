import Papers.AcornEquality
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

namespace Pack

lemma mul_bot (P Q : Pack) : (P.times Q).bot=P.bot*Q.bot := by
  rw [times,prod,bot,bot,pow_add]
  ring
lemma mul_ok (P Q : Pack) : (P.times Q).value=P.value.times Q.value := by
  have he : (P.times Q).rows=Seven.product Row.plus Row.times P.rows Q.rows := rfl
  apply Seven.ext <;> simp only [value,Seven.map,Seven.times,he,Seven.product,scale,
    mul_bot,Row.read_plus,Row.read_times,div_eq_mul_inv,mul_inv_rev] <;> ring

lemma point_ok : point.value=Seven.time := by
  simp [value,Seven.map,point,scale,Row.read,bot,Seven.time]
lemma angle_ok : angle.value=Seven.scalar c := by
  simp [value,Seven.map,angle,scale,Row.read,bot,Seven.scalar]
lemma ratio_ok (m n : ℕ) (h : 0< n) :
    (ratio m n).value=Seven.scalar ((m:ℝ)/n) := by
  simp [value,Seven.map,ratio,scale,Row.read,bot,Seven.scalar,Nat.sub_add_cancel h]
lemma nil_ok : nil.value=Seven.scalar 0 := by
  simp [nil,ratio_ok 0 1 one_pos]
end Pack

end PL01.Family.TwoQuery.Slate.Expansion
