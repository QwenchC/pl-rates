import Papers.PetalMargins
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

theorem Needs.base (N : Needs a R r d x y q F₀ F₂ J₀ J₂)
    (A : First x y z R F₀ F₂ T) (B : Second x y z r J₀ J₂ Y)
    (ha : 0<a) (hy : 0<y) (hq : Planar.cost a w+z^2=q/a) :
    Base a R r (1+d) x y z w (track a R tip₀ T) (track a r (tip₁ d x y) Y) := by
  refine ⟨A.run.order,B.run.order,.inl hy.ne',track_tip ..,track_tip ..,A.run.fast ha _,
    B.run.fast ha _,?_,?_⟩
  · intro t ht i
    apply sub_nonneg.mp
    apply le_trans _ (A.margins ha hq d r ht i)
    fin_cases i
    · exact le_rfl
    · exact N.M
    · exact div_nonneg N.F ha.le
  intro t ht i
  apply sub_nonneg.mp
  apply le_trans _ (B.margins ha hq d R ht i)
  fin_cases i
  · exact N.dmin
  · exact le_rfl
  · exact div_nonneg N.J ha.le

lemma Needs.cover (N : Needs a R r d x y q F₀ F₂ J₀ J₂)
    (A : First x y z R F₀ F₂ T) (B : Second x y z r J₀ J₂ Y)
    (ha : 0<a) (hy : 0<y) (hq : Planar.cost a w+z^2=q/a) :
    covered a R z w (1+d) :=
  ⟨r,x,y,_,_,N.base A B ha hy hq⟩

end PL01.Family.TwoQuery.Pattern
