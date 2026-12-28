import Papers.AsterEastPay
import Papers.AsterWestPay
import Papers.AsterGram
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
namespace Fit
variable (X : Fit)

lemma payment₀ :
    X.P.K*X.R^2=X.dur₀+2*(X.u*X.F₀+X.P.U 2*X.F₂) := by
  rw [X.u₂]
  by_cases h : X.g=0
  · rw [X.P_atom h,atom_K,X.zero h]
    simp [dur₀,Lens.duration,A,N,pairA,tailA,h]
  rw [X.P_active h]
  exact (X.active h).pay _
lemma payment₁ :
    X.T.K*X.r^2=X.dur₁+2*(X.T.U 0*X.J₀+X.T.U 2*X.J₂) := by
  rw [X.v₀,X.v₂]
  exact X.next.pay _
lemma fpay : X.F₀=(X.R^2-X.r^2)/2-X.a*(X.d*X.x+(X.x^2+X.y^2)) := by
  have he : merit X.a X.R X.r X.d X.x X.y X.F₀=0 := X.merit_eq
  have ha := X.pos
  rw [merit,scale] at he
  field_simp at he ⊢
  linarith
lemma jpay : X.J₀=X.a*(X.d+X.x)-(X.R^2-X.r^2)/2 := by
  have he : offset X.a X.R X.r X.d X.x X.J₀=0 := X.d_eq
  have ha := X.pos
  rw [offset,scale] at he
  field_simp at he ⊢
  linarith
lemma reference : X.Q*(X.a+X.R^2)=2*X.q-X.a*X.z^2 :=
  (eq_div_iff (add_pos_of_pos_of_nonneg X.pos (sq_nonneg _)).ne').mp X.ratio

lemma total_price : X.dur₀+X.dur₁=X.a*(X.Q+X.z^2+2*X.u*X.y^2) := by
  have hp := X.payment₀
  have ht := X.payment₁
  have hK₀ : X.P.K=X.u+X.P.U 2-X.T.U 0-X.Q := by linarith [X.first_total,X.u₁]
  have hK₁ : X.T.K=X.T.U 0+X.T.U 2-X.u := by linarith [X.second_total,X.u₁]
  have hJ : X.J₂=X.r^2/2-X.q := by rw [J₂,X.q_eq];ring
  rw [hK₀,X.fpay,X.mass_F,X.v₀] at hp
  rw [hK₁,X.jpay,X.v₀,hJ] at ht
  linear_combination (norm:=ring) -hp-ht-X.reference+2*X.q*X.weights

lemma Stationary.certificate {X : Fit} (H : X.Stationary) :
    Certificate X.P X.T X.Q X.d X.out X.adj := by
  refine ⟨H.balance,?_⟩
  have he := X.total_trace
  rw [X.total_price,H.ll,show 2*X.x*Dual.L X.P X.T 0 1=X.x*(X.d*X.u-X.u*X.x) by
    rw [← H.xy_eq];ring,
    show X.z^2*Dual.L X.P X.T 2 2=X.z^2/2 by linear_combination (norm:=ring) X.z^2/2*H.rr] at he
  rw [defect,X.v₀]
  apply mul_left_cancel₀ X.pos.ne'
  linear_combination (norm:=ring) he/2
end Fit

end PL01.Family.TwoQuery.Pattern
