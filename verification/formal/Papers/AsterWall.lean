import Papers.AsterMasses
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
namespace Fit
variable (X : Fit)

lemma all_contacts :
    contact X.P X.R 0 X.X₀ g₀ 0 ∧
    contact X.P X.R 1 X.X₀ (g₁ X.x X.y) X.F₀ ∧
    contact X.P X.R 2 X.X₀ (g₂ X.z) X.F₂ ∧
    contact X.T X.r 0 X.X₁ g₀ X.J₀ ∧
    contact X.T X.r 1 X.X₁ (g₁ X.x X.y) 0 ∧
    contact X.T X.r 2 X.X₁ (g₂ X.z) X.J₂ := by
  suffices contact X.P X.R 0 X.X₀ g₀ 0 ∧ contact X.P X.R 1 X.X₀ (g₁ X.x X.y) X.F₀ ∧
      contact X.P X.R 2 X.X₀ (g₂ X.z) X.F₂ from
    ⟨this.1,this.2.1,this.2.2,X.next.contact₀ X.pos,X.next.contact₁ X.pos,X.next.contact₂ X.pos⟩
  by_cases h : X.g=0
  · rw [X.P_atom h,X.zero h]
    exact ⟨(atom_held _ _ _ _).terminal _ _,(atom_held _ _ _ _).terminal _ _,
      contact.null (atom_U _ _ 2) _ _ _⟩
  rw [X.P_active h]
  exact ⟨(X.active h).contact₀ X.pos,(X.active h).contact₁ X.pos,(X.active h).contact₂ X.pos⟩

def wall (i : Fin 3) (Y : Space) : ℝ :=
  ![Planar.cost X.a X.R+(Y 0+1),
    Planar.cost X.a X.r+X.x*(Y 0+(1+X.d)+X.x)+X.y*(Y 1+X.y),X.q/X.a+X.z*Y 2] i
def path₀ := track X.a X.R tip₀ X.X₀
def path₁ := track X.a X.r (tip₁ X.d X.x X.y) X.X₁
lemma cx : Continuous X.X₀ := X.first.first.run.cont
lemma cy : Continuous X.X₁ := X.next.second.run.cont

lemma hit₀ (i : Fin 3) (t : ℝ) (ht : t∈(X.P.law i).μ.support) :
    X.wall i (X.path₀ (X.R*t))=Planar.cost X.a (X.R*t) := by
  obtain ⟨h₀,h₁,h₂,_⟩ := X.all_contacts
  fin_cases i
  · have h := h₀.actual X.cx X.a tip₀ t ht
    rw [dot₀,dot₀,zero_div] at h
    change _=Planar.cost X.a X.R-(-1)-0 at h
    change Planar.cost X.a X.R+(track X.a X.R tip₀ X.X₀ (X.R*t) 0+1)=_
    linarith
  · have h := h₁.actual X.cx X.a tip₀ t ht
    have m : merit X.a X.R X.r X.d X.x X.y X.F₀=0 := X.merit_eq
    rw [merit,scale_eq] at m
    rw [dot₁,dot₁] at h
    change _=Planar.cost X.a X.R-(X.x*(-1)+X.y*0)-X.F₀/X.a at h
    change Planar.cost X.a X.r+X.x*(track X.a X.R tip₀ X.X₀ (X.R*t) 0+(1+X.d)+X.x)+
      X.y*(track X.a X.R tip₀ X.X₀ (X.R*t) 1+X.y)=_
    linarith
  · have h := h₂.actual X.cx X.a tip₀ t ht
    rw [dot₂,dot₂] at h
    change _=Planar.cost X.a X.R-X.z*0-X.F₂/X.a at h
    change X.q/X.a+X.z*track X.a X.R tip₀ X.X₀ (X.R*t) 2=_
    have hF : X.R^2/2-X.q=X.F₂ := by
      rcases X.clear with e|e
      · have hu : X.P.U 2=0 := by rw [X.u₂,mul_assoc,e,mul_zero,zero_div]
        have hf := (held.empty (s:=1) (b:=0) (r:=X.R) hu).support t ht
        linarith [hf.1,hf.2]
      exact e
    rw [← hF,sub_div,div_div,← Planar.cost] at h
    linarith
end Fit

end PL01.Family.TwoQuery.Pattern
