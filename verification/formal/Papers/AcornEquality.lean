import Papers.AcornPack
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

namespace Pack
variable {P Q : Pack}
def denom (P Q : Pack) := ((P.den+1:ℕ):ℝ)*(Q.den+1:ℕ)*c^(P.height Q)
lemma flip (P Q : Pack) : denom Q P=denom P Q := by rw [denom,denom,height,height,max_comm];ring
lemma above (P Q : Pack) : 0<denom P Q := by have := pos;unfold denom;positivity
lemma raised (P Q : Pack) (r : Row) : Row.read c (P.promote Q r)=denom P Q*P.scale r :=
  P.move Q r
lemma equal (h : P.same Q=true) : P.value=Q.value := by
  have he := Seven.eq_of_same (P:=P.top Q) (Q:=Q.top P) h c
  have ha := (above P Q).ne'
  ext
  · have hi := congrArg Seven.a0 he
    simp only [top,Seven.map,raised,flip P Q] at hi
    exact mul_left_cancel₀ ha hi
  · have hi := congrArg Seven.a1 he
    simp only [top,Seven.map,raised,flip P Q] at hi
    exact mul_left_cancel₀ ha hi
  · have hi := congrArg Seven.a2 he
    simp only [top,Seven.map,raised,flip P Q] at hi
    exact mul_left_cancel₀ ha hi
  · have hi := congrArg Seven.a3 he
    simp only [top,Seven.map,raised,flip P Q] at hi
    exact mul_left_cancel₀ ha hi
  · have hi := congrArg Seven.a4 he
    simp only [top,Seven.map,raised,flip P Q] at hi
    exact mul_left_cancel₀ ha hi
  · have hi := congrArg Seven.a5 he
    simp only [top,Seven.map,raised,flip P Q] at hi
    exact mul_left_cancel₀ ha hi
  · have hi := congrArg Seven.a6 he
    simp only [top,Seven.map,raised,flip P Q] at hi
    exact mul_left_cancel₀ ha hi
lemma add_ok (P Q : Pack) : (P.plus Q).value=P.value.plus Q.value := by
  have hh : (P.plus Q).bot=denom P Q := prod .. 
  have ha := (above P Q).ne'
  have he (r s : Row) : (P.plus Q).scale (Row.plus (P.promote Q r) (Q.promote P s))=
      P.scale r+Q.scale s := by
    rw [scale,hh,Row.read_plus,raised,raised,flip P Q,← mul_add,mul_div_cancel_left₀ _ ha]
  apply Seven.ext <;> exact he _ _

lemma neg_ok (P : Pack) (r : Row) : P.opposite.scale (Row.scale (-1) r)= -P.scale r := by
  have h : P.opposite.bot=P.bot := rfl
  rw [scale,scale,h,Row.read_scale,Int.cast_neg,Int.cast_one]
  ring

lemma sub_ok (P Q : Pack) : (P.minus Q).value=P.value.minus Q.value := by
  rw [minus,add_ok]
  have h : Q.opposite.value=Q.value.map Neg.neg := by
    apply Seven.ext <;> exact neg_ok _ _
  rw [h]
  simp only [Seven.plus,Seven.minus,Seven.zip,Seven.map,sub_eq_add_neg]
end Pack

end PL01.Family.TwoQuery.Slate.Expansion
