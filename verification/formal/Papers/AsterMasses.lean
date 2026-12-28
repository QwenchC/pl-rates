import Papers.AsterFit
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
namespace Fit
variable (X : Fit)

lemma u₁ : X.P.U 1=X.u := by
  by_cases h : X.g=0
  · rw [X.P_atom h,atom_U];rfl
  rw [X.P_active h,(X.active h).one]
lemma u₂ : X.P.U 2=X.u*X.g*X.s/X.z := by
  by_cases h : X.g=0
  · rw [X.P_atom h,atom_U,h,mul_zero,zero_mul,zero_div];rfl
  rw [X.P_active h,(X.active h).two]
lemma v₀ : X.T.U 0=X.u*X.x := X.next.first_mass X.pos
lemma v₂ : X.T.U 2=X.u*(X.γ/X.z^2+X.j) := X.next.last_mass X.pos
lemma weights : X.P.U 2+X.T.U 2=1 := by rw [X.u₂,X.v₂];exact X.mass
lemma K₀ : X.P.K=X.u*X.g*(X.k^2+X.s/X.z-X.L*X.α) := by
  by_cases h : X.g=0
  · rw [X.P_atom h,atom_K,h,mul_zero,zero_mul]
  rw [X.P_active h,(X.active h).K_shape]
lemma K₁ : X.T.K=X.u*X.γ*(X.t*X.τ+1/X.z^2-X.l*X.β) := X.next.K_eq X.pos
lemma first_total : X.P.U 1+X.P.U 2-X.T.U 0-X.P.K=X.Q := by
  rw [X.v₀,X.tilt_eq]
  by_cases h : X.g=0
  · rw [ite_eq_left h,X.u₁,X.u₂,X.K₀,h,mul_zero,zero_mul,zero_div,zero_mul];ring
  rw [ite_eq_right h,X.P_active h]
  exact (X.active h).total_eq _
lemma second_total : X.P.U 1+X.T.K=X.T.U 0+X.T.U 2 := by
  rw [X.u₁]; exact X.next.total_eq X.pos

def sum (i j : Fin 3) := X.A.mat i j+X.N.mat i j+(X.B.mat i j+X.J.mat i j)
lemma moment₀ (i j : Fin 3) : X.P.L i j=(X.A.mat i j+X.N.mat i j)/(2*X.a) := by
  by_cases h : X.g=0
  · rw [X.P_atom h,atom_L]
    simp [A,N,Lens.mat,pairA,tailA,form,h]
  rw [X.P_active h]
  exact (X.active h).L_eq _ _ _
lemma moment₁ (i j : Fin 3) : X.T.L i j=(X.B.mat i j+X.J.mat i j)/(2*X.a) :=
  X.next.L_eq _ _ _
lemma moment (i j : Fin 3) : Dual.L X.P X.T i j=X.sum i j/(2*X.a) := by
  rw [Dual.L,X.moment₀,X.moment₁,← add_div,sum]
lemma mass_F : X.P.U 2*X.F₂=X.P.U 2*(X.R^2/2-X.q) := by
  rcases X.clear with h|h
  · rw [X.u₂,mul_assoc X.u,h,mul_zero,zero_div,zero_mul,zero_mul]
  rw [h,F₂]
end Fit

end PL01.Family.TwoQuery.Pattern
