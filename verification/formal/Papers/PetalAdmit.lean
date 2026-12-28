import Papers.PetalPrelude
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

@[simp] lemma gap_same (v h : ℝ) : gap v h h=0 := by simp [gap,sag,angle]
@[simp] lemma m_one_same (v h : ℝ) : m₁ v h h=0 := by simp [m₁]

theorem West.truncated (A₀ : West x y z k V W s L L R) :
    First x y z R 0 (z*sag W (1/z) s) (leg₀ k W s L V) := by
  simpa [f₀,f₂] using A₀.first
theorem East.pair_only (A₁ : East x y z k V b o w τ t l l r) :
    Second x y z r (o*sag w τ t) 0 (leg₁ x y b z o w t l V) := by
  simpa [j₀,j₂] using A₁.second
theorem regular (A₀ : West x y z k V W s L α R)
    (A₁ : East x y z k V b o w τ t l β r)
    (N : Needs a R r d x y q (f₀ x L α) (f₂ z W s L α) (j₀ o w τ t b l β) (j₂ b l β))
    (ha : 0<a) (hq : Planar.cost a u+z^2=q/a) :
    Base a R r (1+d) x y z u (track a R tip₀ (leg₀ k W s L V))
      (track a r (tip₁ d x y) (leg₁ x y b z o w t l V)) :=
  N.base A₀.first A₁.second ha A₀.pos hq

/-- A piecewise family only needs continuity of its scalar step. -/
theorem Docked.extend {ι : Type*} [TopologicalSpace ι] {I : Set ι} {step : ι → ℝ}
    (Dk : Docked a R z w h) (hw : w∈Icc 0 z)
    (M : Base a R r d 0 b z w T Y) (hc : IsPreconnected I) (hs : ContinuousOn step I)
    (hh : h∈step '' I) (hd : d∈step '' I) (hi : ∀ v∈I,covered a R z w (step v)) :
    Bridge a R z w := by
  apply Dk.bridge hw M (hc.image step hs) hh hd
  rintro _ ⟨v,hv,rfl⟩
  exact hi v hv

end PL01.Family.TwoQuery.Pattern
