import Papers.AsterFit
import Papers.AsterImage
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
namespace Fit
variable (X : Fit)

lemma AD : realize X.x X.y X.z X.A.D=d₀ X.k := by
  have hy := X.hy
  ext i
  fin_cases i <;> simp [realize,A,pairA,d₀,Planar.point] <;> field_simp
  ring
lemma AZ : realize X.x X.y X.z X.A.Z=e₂ := by
  have hz := X.hz
  ext i
  fin_cases i <;> simp [realize,A,pairA,e₂,Planar.point]
  field_simp
lemma ND : realize X.x X.y X.z X.N.D=g₀ := by
  ext i
  fin_cases i <;> simp [realize,N,tailA,g₀,Planar.point]
lemma NZ : realize X.x X.y X.z X.N.Z=n₀ X.k X.s X.L := by
  have hz := X.hz
  have hy := X.hy
  have hl := X.first.span
  ext i
  fin_cases i <;> simp [realize,N,tailA,n₀,Planar.point] <;> field_simp
  ring
lemma BD : realize X.x X.y X.z X.B.D=d₁ X.x X.y X.b X.z := by
  have hz := X.hz
  have hb := X.next.side
  ext i
  fin_cases i <;> simp [realize,B,pairB,d₁,Planar.point] <;> field_simp
lemma BZ : realize X.x X.y X.z X.B.Z=n₁ X.x X.o X.b := by
  have ho := X.next.front
  have hb := X.next.side
  have h : X.y=X.o*X.b := by rw [X.next.orient,div_mul_cancel₀ _ hb.ne']
  ext i
  fin_cases i <;> simp [realize,B,pairB,n₁,Planar.point,h]
  · field_simp
    have e := X.next.norm
    field_simp at e
    linarith
  field_simp
lemma JD : realize X.x X.y X.z X.J.D=e₁ X.x X.y X.b := by
  ext i
  fin_cases i <;> simp [realize,J,tailB,e₁,Planar.point] <;> ring
lemma JZ : realize X.x X.y X.z X.J.Z=z₁ X.x X.o X.b X.z X.t X.l := by
  have ho := X.next.front
  have hb := X.next.side
  have hl := X.next.span
  have hz := X.hz
  have h : X.y=X.o*X.b := by rw [X.next.orient,div_mul_cancel₀ _ hb.ne']
  ext i
  fin_cases i <;> simp [realize,J,tailB,z₁,Planar.point,h]
  · field_simp
    have e := X.next.norm
    field_simp at e
    linear_combination (norm:=ring) -X.t*e
  · field_simp
  field_simp
lemma iA : image X.x X.y X.z X.A=arr₀ X.k X.ρ := by
  funext t;rw [image,X.AD,X.AZ];rfl
lemma iN : image X.x X.y X.z X.N=out₀ X.k X.s X.L := by
  funext t;rw [image,X.ND,X.NZ];rfl
lemma iB : image X.x X.y X.z X.B=arr₁ X.x X.y X.b X.z X.o X.w := by
  funext t;rw [image,X.BD,X.BZ];rfl
lemma iJ : image X.x X.y X.z X.J=out₁ X.x X.y X.b X.z X.o X.t X.l := by
  funext t;rw [image,X.JD,X.JZ];rfl
end Fit

end PL01.Family.TwoQuery.Pattern
