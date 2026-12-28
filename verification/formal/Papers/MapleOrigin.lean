import Papers.MapleGood
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
namespace Seed
variable (H : X.Root)
include H

lemma origin_side : X.x^2<X.B := by rw [H.ellipse];exact lt_add_of_pos_right _ (sq_pos_of_pos H.side)
lemma good : (origin X).Good X.z :=
  ⟨H.Bpos,origin_side H,H.xB.trans H.B1,H.height,H.beta⟩
omit H in
lemma x (X : Chart) : (origin X).x=X.x := rfl
omit H in
lemma B (X : Chart) : (origin X).B=X.B := rfl
omit H in
lemma t (X : Chart) : (origin X).t=X.t := rfl
omit H in
lemma β (X : Chart) : (origin X).β=X.β := rfl
lemma b : (origin X).b=X.b := by
  rw [Node.b,B X,← H.b2,Real.sqrt_sq H.base.le]
lemma y : (origin X).y=X.y := by
  rw [Node.y,B X,x X,H.ellipse,add_sub_cancel_left,Real.sqrt_sq H.side.le]
lemma o : (origin X).o=X.o := by rw [Node.o,y H,b H,← H.orient]
lemma k : (origin X).k=X.k := by
  rw [Node.k,x X,y H,div_eq_iff H.side.ne'];linarith [H.cent]
lemma τ : (origin X).τ=X.τ := by
  rw [Node.τ,x X,B X,o H,div_eq_iff H.front.ne'];linarith [H.angle]
lemma l : (origin X).l X.z=X.l := by
  rw [Node.l,t X,lengthT,H.z2,← H.single,Real.sqrt_sq H.last.le]
lemma w : (origin X).w X.z=X.w := by
  rw [Node.w,B X,H.z2,← H.right,Real.sqrt_div one_pos.le,sqrt_one,Real.sqrt_sq H.pw.le,
    one_div_one_div]
lemma r2 : (origin X).r2=X.r2 := by rw [Node.r2,B X,β X,← H.small]
lemma S : (origin X).S X=X.S := by
  rw [Node.S,r2 H,H.total,add_sub_cancel_left,mul_div_cancel_left₀ _ (mul_pos two_pos H.pos).ne']
lemma J₂ : (origin X).J₂ X.z=X.J₂ := by rw [Node.J₂,b H,l H,β X];rfl
lemma J₀ : (origin X).J₀ X.z=X.J₀ := by rw [Node.J₀,o H,w H,τ H,t X,b H,l H,β X];rfl
lemma before : (origin X).before X := by rw [Node.before,r2 H,J₂ H,← H.offer]
lemma d : (origin X).d X=X.d := by rw [Node.d,S H,x X,J₀ H,← H.step]
lemma free : (origin X).free X=X.F₀/X.a := by
  rw [Node.free,S H,x X,d H,B X];exact sub_eq_zero.mp H.match₀
lemma net : (origin X).net X=X.F₀ := by
  rw [Node.net,free H,mul_div_cancel₀ _ H.pos.ne']
lemma width : Pattern.width X.k=X.W := by
  apply reach_eq one_pos H.pW
  rw [H.left];norm_num
lemma diag : cornerLength X.k X.s=X.L := by
  rw [cornerLength,← H.length,Real.sqrt_sq (H.alpha.trans_le H.long).le]
lemma start : pointFee X.x X.α X.k X.s=X.F₀ := by rw [pointFee,diag H];rfl
lemma west : westFee X.z X.α X.k X.s=X.F₂ := by rw [westFee,width H,diag H];rfl
end Seed

end PL01.Family.TwoQuery.Slate.Motion

