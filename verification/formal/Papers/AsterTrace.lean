import Papers.AsterImage
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

def diagonal (I : Lens) (x y z : ℝ) :=
  I.mat 0 0+2*x*I.mat 0 1+(x^2+y^2)*I.mat 1 1+z^2*I.mat 2 2
lemma diagonal_eq (I : Lens) (x y z : ℝ) :
    diagonal I x y z=physical I x y z 0 0+physical I x y z 1 1+physical I x y z 2 2 := by
  rw [physical₁₁,physical₂₂,diagonal]
  simp only [physical,form,realize,Lens.mat]
  simp [Planar.point]
  ring
lemma trace_form (D Z : Space) (v h k c : ℝ)
    (hv : 0<v) (hd : ⟪D,D⟫=1/v^2) (hz : ⟪Z,Z⟫=1) (ho : ⟪D,Z⟫=0) :
    form v h k c D Z 0 0+form v h k c D Z 1 1+form v h k c D Z 2 2=c*angle v h k := by
  have he : form v h k c D Z 0 0+form v h k c D Z 1 1+form v h k c D Z 2 2=
      c*(⟪D,D⟫*m₂ v h k+2*⟪D,Z⟫*m₁ v h k+⟪Z,Z⟫*m₀ v h k) := by
    simp only [form,dot]
    ring
  rw [he,hd,hz,ho,m₂]
  field_simp
  ring
lemma Lens.trace (I : Lens) (hv : 0<I.v)
    (hd : ⟪realize x y z I.D,realize x y z I.D⟫=1/I.v^2)
    (hz : ⟪realize x y z I.Z,realize x y z I.Z⟫=1)
    (ho : ⟪realize x y z I.D,realize x y z I.Z⟫=0) :
    diagonal I x y z=I.duration := by
  rw [diagonal_eq]
  exact trace_form _ _ _ _ _ _ hv hd hz ho

end PL01.Family.TwoQuery.Pattern
