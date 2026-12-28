import Papers.AsterMotion
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual

lemma Lens.row (I : Lens) {i : Fin 3} (h : I.D i=0) (j : Fin 3) :
    I.mat i j=I.c*I.Z i*I.displacement j := by
  rw [Lens.mat,form,Lens.displacement,totalStep,h]
  ring
lemma Lens.col (I : Lens) {j : Fin 3} (h : I.D j=0) (i : Fin 3) :
    I.mat i j=I.c*I.Z j*I.displacement i := by
  rw [Lens.mat,form,Lens.displacement,totalStep,h]
  ring
namespace Fit
variable (X : Fit)

lemma A₂ : X.A.c*X.A.Z 2=X.P.U 2 := by
  rw [X.u₂]
  change X.u*X.g*X.s*(1/X.z)=_
  ring
lemma N₂ : X.N.c*X.N.Z 2=X.P.U 2 := by
  have h := X.first.span
  rw [X.u₂]
  change X.u*X.g*X.L*(X.s/(X.z*X.L))=_
  have hz := X.hz
  field_simp
lemma B₀ : X.B.c*X.B.Z 0=X.T.U 0 := by
  rw [X.v₀]
  change X.u*X.γ*X.t*(1/X.o)=_
  rw [mul_assoc X.u X.γ X.t,X.next.mass]
  have h := X.next.front
  field_simp
lemma J₀_mass : X.J.c*X.J.Z 0=X.T.U 0 := by
  rw [X.v₀]
  change X.u*X.γ*X.l*(X.t/(X.o*X.l))=_
  have h := X.next.front
  have hl := X.next.span
  field_simp
  linear_combination (norm:=ring) X.u*X.next.mass
lemma fixed_2 (i : Fin 3) : 2*X.P.L i 2=X.P.U 2*X.raw₀ i/X.a := by
  rw [X.moment₀,X.A.col (j:=2) rfl,X.N.col (j:=2) rfl,X.A₂,X.N₂,raw₀]
  ring
lemma fixed_0 (j : Fin 3) : 2*X.T.L 0 j=X.T.U 0*X.raw₁ j/X.a := by
  rw [X.moment₁,X.B.row (i:=0) rfl,X.J.row (i:=0) rfl,X.B₀,X.J₀_mass,raw₁]
  ring
end Fit

end PL01.Family.TwoQuery.Pattern
