import Papers.AsterDepthTerms
import Papers.AsterDepthBounds
import Papers.AsterPrice
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
namespace Fit
variable (X : Fit)

lemma work₀ : (X.P.U 2-X.P.before 2)*X.R^2=X.A.budget 2+X.N.budget 2 := by
  by_cases h : X.g=0
  · rw [X.P_atom h]
    have he := (atom_roll X.gain).energy_eq X.pos 2
    simp [area] at he
    change (atomLaw X.pos X.gain).U 2-(atomLaw X.pos X.gain).before 2=0 at he
    rw [he]
    simp [A,N,Lens.budget,pairA,tailA,h]
  rw [X.P_active h]
  exact (X.active h).second _
lemma work₁ : (X.T.U 2-X.T.before 2)*X.r^2=X.B.budget 2+X.J.budget 2 :=
  X.next.second_moment _
lemma price₀ : (X.P.U 2-X.P.before 2)*X.R^2/2-X.z^2*(X.A.mat 2 2+X.N.mat 2 2)=
    X.P.U 2*X.F₂ := by
  rw [X.work₀,X.u₂,F₂,f₂,A,N]
  linear_combination (norm:=ring)
    pair_depthA X.hz X.x X.y X.k X.ρ X.s X.u X.g +
    tail_depthA X.hz X.first.span X.x X.y X.k X.s X.α X.u X.g
lemma price₁ : (X.T.U 2-X.T.before 2)*X.r^2/2-X.z^2*(X.B.mat 2 2+X.J.mat 2 2)=
    X.T.U 2*X.J₂ := by
  rw [X.work₁,X.v₂,J₂,j₂,B,J]
  linear_combination (norm:=ring)
    pair_depthB X.hz X.x X.b X.o X.w X.τ X.t X.u X.γ +
    tail_depthB X.hz X.next.span X.x X.b X.o X.t X.β X.u X.γ -
    X.u*X.next.right_zero
lemma range₀ : held X.P X.R 2 X.V X.w := by
  by_cases h : X.g=0
  · apply held.empty
    rw [X.u₂,h,mul_zero,zero_mul,zero_div]
  rw [X.P_active h]
  exact ((X.active h).held₂ X.pos).mono le_rfl
    (X.next.early.trans (reach_le X.next.width _))
lemma range₁ : held X.T X.r 2 X.V X.w := X.next.two_range X.pos
lemma range_total :
    X.P.before 2*X.R^2+X.T.before 2*X.r^2∈Icc (X.V^2) (X.w^2) := by
  obtain ⟨h,k⟩ := X.range₀.bounds X.first.depth.le
  obtain ⟨i,j⟩ := X.range₁.bounds X.first.depth.le
  constructor
  · convert add_le_add h i using 1
    rw [← add_mul,X.weights,one_mul]
  convert add_le_add k j using 1
  rw [← add_mul,X.weights,one_mul]

namespace Stationary
variable {X : Fit} (H : X.Stationary)
include H
lemma third_identity :
    X.P.before 2*X.R^2+X.T.before 2*X.r^2=2*(X.q-X.a*X.z^2) := by
  have h := X.price₀
  rw [X.mass_F] at h
  have h' := X.price₁
  rw [show X.J₂=X.r^2/2-X.q by rw [J₂,X.q_eq];ring] at h'
  have he : X.sum 2 2=X.a := by rw [X.sum_eq];linear_combination (norm:=ring) X.a*H.rr
  rw [sum] at he
  linear_combination (norm:=ring) -2*h-2*h'+2*X.q*X.weights-2*X.z^2*he
lemma third_bounds : 0<X.q-X.a*X.z^2 ∧ X.q-X.a*X.z^2<X.z^2/2 := by
  have hv := sq_pos_of_pos X.first.depth
  have hw := pow_lt_pow_left₀ X.next.short X.next.width.le (by decide : (2:ℕ)≠0)
  have h := H.third_identity
  constructor <;> linarith [X.range_total.1,X.range_total.2]
end Stationary
end Fit

end PL01.Family.TwoQuery.Pattern
