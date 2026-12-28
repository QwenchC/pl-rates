import Papers.PetalBelow
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

lemma landing_of_equal (hy : 0<y) (hz : 0<z) (hx : x^2+y^2=x) :
    Landing x y z (y/x) (reach (√x) (1/z)) (√x) := by
  have h : 0<x := by nlinarith [sq_pos_of_pos hy]
  have h' := sqrt_pos.mpr h
  have e : 1/(√x)^2=1+(y/x)^2 := by
    rw [sq_sqrt h.le]
    field_simp
    linarith
  refine ⟨⟨hy,hz,(div_pos hy h).le,?_,reach_pos h' _,?_⟩,h',e,(sq_sqrt h.le).symm⟩
  · field_simp
    linarith
  rw [reach_sq h',one_div_one_div,e,div_pow (1:ℝ) z,one_pow]

theorem Landing.from_paths (E : Landing x y z k V b)
    (ha : 0<a) (hr : r≤R) (hb : r≤b) (hd : d=scale a R r-x)
    (M : Base a R r (1+d) x y z w (track a R tip₀ (port k b V))
      (track a r (tip₁ d x y) (port k b V))) : Docked a R z w (1+d) := by
  rcases le_total V R with h|h
  · exact E.dock ha ⟨E.depth.le,h⟩ E.well.le hr hb hd M
  exact E.dock ha ⟨M.Rpos,le_rfl⟩ (h.trans E.well.le) hr hb hd (E.short_base M ha hr h)

/-- Paper III, §5, prelude lemma. Both integrals stop at their respective radii.
They automatically stay on the constant portion when that radius is at most V. -/
theorem prelude (ha : 0<a) (hy : 0<y) (hz : 0<z)
    (hx : x^2+y^2=x) (hr : r≤ min (√x) R) (hd : d=scale a R r-x)
    (M : let F := port (y/x) (√x) (reach (√x) (1/z))
         Base a R r (1+d) x y z w (track a R tip₀ F) (track a r (tip₁ d x y) F)) :
    ∀ u≤1+d,covered a R z w u :=
  ((landing_of_equal hy hz hx).from_paths ha (le_min_iff.mp hr).2 (le_min_iff.mp hr).1 hd M).prelude hz.le

theorem Docked.bridge (Dk : Docked a R z w h) (hw : w∈Icc 0 z)
    (M : Base a R r d 0 b z w T Y) {I : Set ℝ} (hc : IsPreconnected I)
    (hh : h∈I) (hd : d∈I) (hi : ∀ u∈I,covered a R z w u) :
    Bridge a R z w := by
  obtain ⟨r',v,y,κ,X,Z,hf,hb,hr,hy,hs,rfl⟩ := Dk
  exact ⟨hw.1,hw.2,r',v,y,κ,X,Z,hf,hb,hr,hy,hs,r,d,b,T,Y,M,I,hc,hh,hd,hi⟩

end PL01.Family.TwoQuery.Pattern
