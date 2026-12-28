import Papers.AsterDirections
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual

lemma Lens.Ready.price {I : Lens} (L : I.Ready) {x y z : ℝ}
    (hn : ‖image x y z I I.hi‖=1) :
    ‖realize x y z (I.along I.k)‖/I.hi=I.c/(I.hi^2*I.k) := by
  have hr := L.hi_pos
  have hk := L.arc.last
  have he := L.sheet.po _ ⟨L.sheet.sorted,le_rfl⟩
  rw [← L.endval,L.mass_eq x y z ⟨L.sheet.sorted,le_rfl⟩,
    norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_pos he,L.bottom]
  field_simp
namespace Fit
variable (X : Fit)

def pre₀ : Vec := if X.g=0 then 0 else X.N.along X.N.k
def pre₁ : Vec := X.J.along X.J.k
lemma before₀ : X.P.K=(∑ i,X.pre₀ i)-‖realize X.x X.y X.z X.pre₀‖/X.R := by
  by_cases h : X.g=0
  · rw [X.P_atom h,atom_K,pre₀,ite_eq_left h]
    have eh : realize X.x X.y X.z 0=0 := by
      ext i;fin_cases i <;> simp [realize,Planar.point]
    rw [eh]
    simp
  have M := X.active h
  have hk : X.P.K=(∑ i,X.N.along X.N.k i)-X.N.c/(X.N.hi^2*X.N.k) := by
    rw [X.P_active h]
    exact M.duo.cost _
  have hr : X.N.hi=X.R := M.last_radius
  have he : ‖image X.x X.y X.z X.N X.N.hi‖=1 := by
    rw [X.iN,hr]
    exact X.first.depart.norm _ ⟨X.first.late,le_rfl⟩
  rw [hk,pre₀,ite_eq_right h,← hr,Lens.Ready.price (I:=X.N) M.last_ready he]
lemma before₁ : X.T.K=(∑ i,X.pre₁ i)-‖realize X.x X.y X.z X.pre₁‖/X.r := by
  have hk : X.T.K=(∑ i,X.J.along X.J.k i)-X.J.c/(X.J.hi^2*X.J.k) := by
    have he := X.next.duo.cost X.pos
    rw [X.next.duo.roll.cost_eq,X.next.startA,X.next.finishB] at he
    rw [T,EastLaw.law,X.next.roll.cost_eq,show X.J.hi=X.r from X.next.finishB]
    exact he
  have hr : X.J.hi=X.r := X.next.finishB
  have he : ‖image X.x X.y X.z X.J X.J.hi‖=1 := by
    rw [X.iJ,hr]
    exact X.next.depart.norm _ ⟨X.next.late,le_rfl⟩
  rw [hk,pre₁,← hr,Lens.Ready.price (I:=X.J) X.next.tail_ready he]
lemma atom₁ :
    X.T.U 0=X.pre₁ 0 ∧ X.T.U 1=X.pre₁ 1 ∧ X.T.U 2=X.pre₁ 2+X.u*X.j := by
  refine ⟨X.v₀.trans X.next.before₀.symm,(X.next.U_eq X.pos 1).trans X.next.before₁.symm,?_⟩
  rw [X.v₂,mul_add,show X.pre₁ 2=X.u*(X.γ/X.z^2) from X.next.before₂]
lemma atom₀ : (X.g=0 ∧ X.pre₀=0 ∧ Coin.atom X.P 1 1=X.u) ∨
    (X.g≠0 ∧ X.pre₀=X.P.U) := by
  by_cases h : X.g=0
  · exact .inl ⟨h,by rw [pre₀,ite_eq_left h],by rw [X.P_atom h,atom_only]⟩
  right
  refine ⟨h,?_⟩
  rw [pre₀,ite_eq_right h,X.P_active h]
  funext i
  exact (congrFun (X.active h).end_match i).trans ((X.active h).mass X.pos i).symm
end Fit

end PL01.Family.TwoQuery.Pattern
