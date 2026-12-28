import Papers.AsterWall
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
namespace Fit
variable (X : Fit)

lemma hit₁ (i : Fin 3) (t : ℝ) (ht : t∈(X.T.law i).μ.support) :
    X.wall i (X.path₁ (X.r*t))=Planar.cost X.a (X.r*t) := by
  obtain ⟨_,_,_,h₀,h₁,h₂⟩ := X.all_contacts
  fin_cases i
  · have h := h₀.actual X.cy X.a (tip₁ X.d X.x X.y) t ht
    have m : offset X.a X.R X.r X.d X.x X.J₀=0 := X.d_eq
    rw [offset,scale_eq] at m
    rw [dot₀,dot₀] at h
    change _=Planar.cost X.a X.r-(-(1+X.d)-X.x)-X.J₀/X.a at h
    change Planar.cost X.a X.R+(track X.a X.r (tip₁ X.d X.x X.y) X.X₁ (X.r*t) 0+1)=_
    linarith
  · have h := h₁.actual X.cy X.a (tip₁ X.d X.x X.y) t ht
    rw [dot₁,dot₁,zero_div] at h
    change _=Planar.cost X.a X.r-(X.x*(-(1+X.d)-X.x)+X.y*(-X.y))-0 at h
    change Planar.cost X.a X.r+X.x*(track X.a X.r (tip₁ X.d X.x X.y) X.X₁ (X.r*t) 0+
      (1+X.d)+X.x)+X.y*(track X.a X.r (tip₁ X.d X.x X.y) X.X₁ (X.r*t) 1+X.y)=_
    linarith
  · have h := h₂.actual X.cy X.a (tip₁ X.d X.x X.y) t ht
    rw [dot₂,dot₂] at h
    change _=Planar.cost X.a X.r-X.z*0-X.J₂/X.a at h
    change X.q/X.a+X.z*track X.a X.r (tip₁ X.d X.x X.y) X.X₁ (X.r*t) 2=_
    rw [X.q_eq,sub_div,div_div,← Planar.cost,← J₂]
    linarith

/-- Paper III §4, weight lemma with support at every point of the closed support. -/
theorem weight_lemma :
    (∀ i,Monotone (X.P.W i) ∧ Monotone (X.T.W i)) ∧
    (∀ i t,0≤X.P.W i t ∧ 0≤X.T.W i t) ∧
    (∀ i t,t∈(X.P.law i).μ.support → X.wall i (X.path₀ (X.R*t))=Planar.cost X.a (X.R*t)) ∧
    (∀ i t,t∈(X.T.law i).μ.support → X.wall i (X.path₁ (X.r*t))=Planar.cost X.a (X.r*t)) ∧
    X.P.U 1=X.u ∧ X.T.U 0=X.u*X.x ∧ X.P.U 2=X.u*X.g*X.s/X.z ∧
    X.T.U 2=X.u*(X.γ/X.z^2+X.j) ∧ X.P.U 2+X.T.U 2=1 ∧
    X.P.U 1+X.T.K=X.T.U 0+X.T.U 2 ∧ X.P.U 1+X.P.U 2-X.T.U 0-X.P.K=X.Q :=
  ⟨fun i => ⟨(X.P.law i).monotone,(X.T.law i).monotone⟩,
   fun i t => ⟨(X.P.law i).density_pos t,(X.T.law i).density_pos t⟩,
   X.hit₀,X.hit₁,X.u₁,X.v₀,X.u₂,X.v₂,X.weights,X.second_total,X.first_total⟩
end Fit

end PL01.Family.TwoQuery.Pattern
