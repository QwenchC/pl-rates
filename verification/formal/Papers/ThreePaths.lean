import Papers.Planar
/-! Paper III. Adding an auxiliary observation gives a function bounded below
on the *whole* output plane. No matching of the last site with an algorithm is needed. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.TwoQuery.Planar
open Interp
variable {a b p z x y h R r w v t u q k : ℝ} {X Y : ℝ → Space}


def site (a R : ℝ) (u G : Space) : Site Space :=
  ⟨u,cost a R+‖G‖^2/2,G⟩
def table (a R r h x y z w u v : ℝ) : Fin 3 → Site Space :=
  ![site a R 0 (ax 0),site a r ((-h) • ax 0) (x • ax 0+y • ax 1),
    site a w (point u v 0) (z • ax 2)]
def sizes (R r w : ℝ) : Fin 3 → ℝ := ![R,r,w]

lemma tableE (i : Fin 3) :
    (table a R r h x y z w u v i).rest=cost a (sizes R r w i) := by
  fin_cases i <;> simp [table,site,sizes,Site.rest]

lemma tableRad (ha : 0<a) (hR : 0 ≤ R) (hr : 0 ≤ r) (hw : 0 ≤ w) (i : Fin 3) :
    rad a (table a R r h x y z w u v i)=sizes R r w i := by
  have hn : 0 ≤ sizes R r w i := by fin_cases i <;> assumption
  rw [rad,tableE,cost,mul_div_cancel₀ _ (by positivity),Real.sqrt_sq hn]

lemma tableY :
    (table a R r h x y z w u v 0).y=point (-1) 0 0 ∧
    (table a R r h x y z w u v 1).y=point (-h-x) (-y) 0 ∧
    (table a R r h x y z w u v 2).y=point u v (-z) := by
  simp [Site.y,table,site,point_axis]
  constructor <;> module

lemma tableCut (i : Fin 3) (P : Space) :
    (table a R r h x y z w u v i).rest+
      ⟪(table a R r h x y z w u v i).g,P-(table a R r h x y z w u v i).y⟫ =
      cut a R r h x y z w i P := by
  rw [tableE]
  fin_cases i
  · erw [tableY.1]
    change cost a R+⟪ax 0,P-point (-1) 0 0⟫=_
    rw [EuclideanSpace.basisFun_inner]
    simp [point,cut]
  · erw [tableY.2.1]
    change cost a r+⟪x • ax 0+y • ax 1,P-point (-h-x) (-y) 0⟫=_
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
      EuclideanSpace.basisFun_inner,EuclideanSpace.basisFun_inner]
    simp [point,cut]; ring
  · erw [tableY.2.2]
    change cost a w+⟪z • ax 2,P-point u v (-z)⟫=_
    rw [real_inner_smul_left,EuclideanSpace.basisFun_inner]
    simp [point,cut]

theorem Base.complete (B : Base a R r h x y z w X Y)
    (ha : 0<a) (hw : 0 ≤ w) (hz : w ≤ z) :
    ∃ u v : ℝ, Paths a (table a R r h x y z w u v) ![X,Y,finalPath a u v w z] := by
  obtain ⟨u,v,h0,h1⟩ := last_place B.side a R r h
  refine ⟨u,v,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [tableE]; exact cost_nn ha _
  · rw [tableRad ha B.Rpos B.rpos hw]
    fin_cases i
    · erw [tableY.1];exact B.tipX
    · erw [tableY.2.1];exact B.tipY
    · erw [tableY.2.2];simp [sizes,finalPath]
  · rw [tableRad ha B.Rpos B.rpos hw]
    fin_cases i
    · exact B.fst
    · exact B.snd
    · exact last_speed ha
  rw [tableRad ha B.Rpos B.rpos hw]
  intro t ht j
  rw [tableCut]
  fin_cases i
  · exact B.capX t ht j
  · exact B.capY t ht j
  have hk := cost_nn ha t
  have hg : good a R r h x y z w t (finalPath a u v w z t) :=
    good_iff.mpr ⟨h0.trans hk,h1.trans hk,last_safe ha hz ht.2⟩
  exact hg j

end PL01.Family.TwoQuery.Planar
