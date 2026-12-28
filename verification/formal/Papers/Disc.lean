import Family.Composite
/-! Paper IV §6. The strict diamond constraint on the angular coordinates. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}


structure Curvature (ℓ K : ℝ) : Prop where
  low : -1 ≤ ℓ
  high : ℓ < 1
  pos : 0 < K
  sq : K^2=1-ℓ

structure Ray (ℓ x r : ℝ) : Prop where
  small : |x|<1
  pos : 0<r
  sq : r^2=1-ℓ*x^2

lemma Ray.neg (H : Ray ℓ x r) : Ray ℓ (-x) r :=
  ⟨by rw [abs_neg];exact H.small,H.pos,by rw [neg_sq];exact H.sq⟩

lemma Ray.lt (H : Ray ℓ x r) : x<1 := (abs_lt.mp H.small).2
lemma Ray.sq_lt (H : Ray ℓ x r) : x^2<1 := by
  have := H.small
  nlinarith only [this,abs_nonneg x,sq_abs x]

lemma Curvature.negative (L : Curvature ℓ K) (H : Ray ℓ x r)
    (h : ℓ ≤ 0) : 1 ≤ r ∧ K-r < 1-x := by
  have hr : 1 ≤ r := by
    nlinarith [H.sq,H.pos,mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg x)]
  refine ⟨hr,?_⟩
  have ht : K^2-r^2 ≤ 1-x^2 := by
    have := H.sq_lt
    linear_combination L.sq-H.sq+(1-x^2)*L.low
  have hx := H.lt
  have := L.pos
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hx.le)]

lemma Curvature.nonneg (L : Curvature ℓ K) (H : Ray ℓ x r)
    (h : 0 ≤ ℓ) : K ≤ r := by
  have hl := L.sq
  nlinarith [H.sq,H.pos,mul_nonneg h (sub_nonneg.mpr H.sq_lt.le)]

lemma Curvature.wing (L : Curvature ℓ K) (X : Ray ℓ x r) (Y : Ray ℓ y s)
    (he : 0 ≤ e) (hx : x=b+e*r) (hy : y=b-e*s) : b+K*e < 1 := by
  rcases le_total 0 ℓ with h|h
  · nlinarith only [X.lt,hx,mul_le_mul_of_nonneg_right (L.nonneg X h) he]
  obtain ⟨hr,hh⟩ := L.negative X h
  have hs := (L.negative Y h).1
  have h1 : e<1 := by
    have hl : x-y<2 := by linarith [X.lt,Y.neg.lt]
    by_contra! hm
    nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ r+s by linarith)]
  nlinarith only [mul_lt_mul_of_pos_right h1 (sub_pos.mpr X.lt),
    mul_le_mul_of_nonneg_right hh.le he,hx,X.lt]

theorem Curvature.diamond (L : Curvature ℓ K) (X : Ray ℓ x r) (Y : Ray ℓ y s)
    (hx : x=b+e*r) (hy : y=b-e*s) : |b|+K*|e|<1 := by
  have helper {x r y s e : ℝ} (X : Ray ℓ x r) (Y : Ray ℓ y s)
      (hx : x=b+e*r) (hy : y=b-e*s) (he : 0 ≤ e) : |b|+K*e<1 := by
    have h1 := L.wing X Y he hx hy
    have h2 := L.wing (b:=-b) Y.neg X.neg he (by linarith) (by linarith)
    exact lt_sub_iff_add_lt.mp (abs_lt.mpr ⟨by linarith,by linarith⟩)
  rcases le_total 0 e with he|he
  · rw [abs_of_nonneg he];exact helper X Y hx hy he
  rw [abs_of_nonpos he]
  exact helper Y X (by linarith) (by linarith) (neg_nonneg.mpr he)

end PL01.Family.PG.Fan
