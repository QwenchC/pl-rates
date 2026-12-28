import Papers.ArcChart
/-! Coordinates of every elementary piece, including the affine-curvature branch. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q : α → Prop} {x y : ℝ}
open scoped RealInnerProductSpace
open Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {X Y W : α → E}
open Interp Interp.Billiard
namespace Charts
variable {a l d s t w r : α → ℝ}
variable {P : α → Arena E ι}

variable [Full R]

lemma primitive (h : Scalar trig R t) (x y : ℝ) :
    Scalar trig R (fun z => PairTest.primitive x y (t z)) := by
  have hy := (arcsin_chart h).add (h.mul (Scalar.one.sub (h.pow 2)).sqrt)
  exact (((Scalar.cst x).mul (h.pow 2)).div .two).add ((Scalar.cst y).mul (hy.div .two))

lemma Dial.bow (H : Dial L R a l) (hd : Scalar L R d) (ht : Scalar L R t)
    (hx : Vec L R X) (hy : Vec L R Y) :
    Vec L R (fun z => stroke (a z) (l z) (d z) (X z) (Y z) (t z)) := by
  have ha := H.base
  have hb := H.bend
  have hw := (ha.mul ht).div hd.sqrt
  have hl := (hd.sub ((ha.mul (ha.sub hb)).mul (ht.pow 2))).sqrt
  have he := H.turns (((ha.mul H.gain).mul ht).div hd.sqrt)
  have h1 := (hx.smul he.2).sub (hy.smul he.1)
  have h2 := (hx.smul he.1).add (hy.smul he.2)
  have hf := ((h1.smul hl).add (h2.smul (ha.mul ht))).smul hb.inv
  rcases H.ok with rfl|⟨e,_⟩
  · exact Vec.branch (hb.eq .zero) (((hx.smul (primitive hw 1 0)).add
      (hy.smul (primitive hw 0 1))).smul (hd.sqrt.div ha)) hf
  simp only [stroke,ite_eq_right (e _)]
  exact hf

omit [Full R] in
lemma ortho (hx : Vec L R X) (hy : Vec L R Y) [FiniteDimensional ℝ E] :
    Good L R (fun z => Ortho (X z) (Y z)) :=
  (hx.norm.eq .one).both ((hy.norm.eq .one).both ((hx.dot hy).eq .zero))

end Charts

end PL01.Family.RealSigns
