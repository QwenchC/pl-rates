import Papers.ElmForms
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable (X : Fit)

lemma west_yy :
    physical X.A X.x X.y X.z 1 1+physical X.N X.x X.y X.z 1 1=
    X.u*Lyy X.g X.k X.s X.L X.ρ X.α X.z := by
  rw [physical,physical,X.AD,X.AZ,X.ND,X.NZ]
  exact left_yy X.first.span _ _ _ _ _ _ _
lemma west_zz :
    physical X.A X.x X.y X.z 2 2+physical X.N X.x X.y X.z 2 2=
    X.u*Lzz X.g X.s X.L X.ρ X.α X.z := by
  rw [physical,physical,X.AD,X.AZ,X.ND,X.NZ]
  exact left_zz X.first.span _ _ X.k _ _ _ _
lemma east_yy :
    physical X.B X.x X.y X.z 1 1+physical X.J X.x X.y X.z 1 1=
    X.u*Ryy X.γ X.x X.y X.b X.w X.t X.τ X.l X.β := by
  rw [physical,physical,X.BD,X.BZ,X.JD,X.JZ]
  exact right_yy X.u X.γ X.x X.y X.b X.o X.z X.w X.t X.τ X.l X.β
lemma east_zz :
    physical X.B X.x X.y X.z 2 2+physical X.J X.x X.y X.z 2 2=
    X.u*Rzz X.γ X.z X.b X.w X.t X.τ X.l X.β := by
  rw [physical,physical,X.BD,X.BZ,X.JD,X.JZ]
  exact right_zz X.next.span X.hz X.u X.γ X.x X.y X.b X.o X.w X.t X.τ X.β
lemma west_yx :
    physical X.A X.x X.y X.z 0 1+physical X.N X.x X.y X.z 0 1=
    X.u*X.y*Lyx X.g X.s X.L X.ρ X.α X.z := by
  rw [physical,physical,X.AD,X.AZ,X.ND,X.NZ]
  have h := left_yx X.first.span X.u X.g X.k X.s X.ρ X.α X.z
  refine h.trans ?_
  rw [Lyx]
  by_cases he : X.g=0
  · simp [he]
  rw [ite_eq_right he,(X.active he).weight,mul_assoc X.u (X.y/X.k),
    div_mul_cancel₀ _ X.steep.ne']
lemma east_displacement :
    X.y*X.raw₁ 1=Ry X.x X.y X.b X.w X.t X.τ X.l X.β := by
  have hy := X.hy
  have hb := X.next.side
  have hl := X.next.span
  simp [Fit.raw₁,Fit.B,Fit.J,Lens.displacement,totalStep,pairB,tailB,Ry,X.next.orient]
  field_simp
  ring
lemma east_yx :
    physical X.B X.x X.y X.z 0 1+physical X.J X.x X.y X.z 0 1=
      X.u*X.y*(X.x*Ryy X.γ X.x X.y X.b X.w X.t X.τ X.l X.β/X.y^2+
        X.x*Ry X.x X.y X.b X.w X.t X.τ X.l X.β/X.y) := by
  have hy := X.hy
  have h := east_yy X
  have hrow : X.B.mat 0 1+X.J.mat 0 1=X.u*X.x*X.raw₁ 1 := by
    rw [X.B.row (i:=0) rfl,X.J.row (i:=0) rfl,X.B₀,X.J₀_mass,X.v₀,Fit.raw₁,mul_add]
  rw [physical₁₁,physical₁₁] at h
  rw [physical₀₁,physical₀₁,← east_displacement X]
  field_simp
  linear_combination (norm:=ring) X.x*h+X.y^2*hrow

end PL01.Family.TwoQuery.Slate
