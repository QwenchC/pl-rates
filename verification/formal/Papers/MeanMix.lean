import Papers.MeanBridge
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}
variable {A : Plan}

structure Interpolates (p q r : Label) (v : ℝ) : Prop where
  weight : v∈Icc (0:ℝ) 1
  zero : idx r=0
  ht : height r=(1-v)*height p+v*height q
  pr : (1-v)*price p+v*price q≤price r
  rad : (1-v)*radius p+v*radius q≤radius r
  top : 0≤price r+β*radius r^2

lemma Interpolates.slack_bound (H : Interpolates p q r v) {s : Label} (hr : 0≤radius s) :
    (1-v)*slack p s+v*slack q s≤ slack r s := by
  unfold slack
  rw [H.ht]
  linear_combination H.pr+radius s*H.rad

lemma Interpolates.compare (H : Interpolates p q r v) (F : Valid c A)
    (hp : Admissible c A p) (hq : Admissible c A q) : Admissible c A r := by
  have hv := H.weight.1
  have hu := sub_nonneg.mpr H.weight.2
  refine ⟨H.zero,H.ht.symm ▸ add_nonneg (mul_nonneg hu hp.hl) (mul_nonneg hv hq.hl),
    (add_nonneg (mul_nonneg hu hp.hr) (mul_nonneg hv hq.hr)).trans H.rad,H.top,?_⟩
  intro j hj
  have h₁ := hp.compare j hj
  have h₂ := hq.compare j hj
  unfold front at h₁ h₂ ⊢
  apply le_trans _ (H.slack_bound (s:=(base c A).label j) (F.pos j hj).2.1)
  linear_combination (1-v)*h₁+v*h₂

lemma join_mix (p : Label) (L K x : ℝ) (hv : v∈Icc (0:ℝ) 1) :
    Interpolates (node L K x) (node L (level L p) (radius p)) (join L K x p v) v := by
  have hb := bp
  have hv₁ := hv.1
  have hv₂ := sub_nonneg.mpr hv.2
  refine ⟨hv,rfl,?_,?_,le_rfl,by simp [join,node,zeroRow,price,radius]⟩
  · simp only [join,ramp,node,zeroRow,height]
    ring
  simp only [join,node,zeroRow,price]
  linear_combination β*v*(1-v)*sq_nonneg (x-radius p)

lemma join_ok (F : Valid c A) (hs : Star c A p) (h : Admissible c A (node L K x))
    (hh : 0< slack (node L K x) p) (hv : v∈Icc (0:ℝ) 1) :
    Stable c A p (join L K x p v) := by
  have hm := join_mix p L K x hv
  refine ⟨hm.compare F h (flatten hs L),?_⟩
  intro e
  rcases hv.2.eq_or_lt with hl|hl
  · subst v
    simp [join,node,radius,zeroRow]
  have he := hm.slack_bound hs.hr
  rw [e,node_gap hs.zi L (level L p)] at he
  linarith only [he,mul_pos (sub_pos.mpr hl) hh]

lemma bridge_mix (L K : ℝ) (hx : 0≤x) (hv : v∈Icc (0:ℝ) 1) :
    Interpolates (zeroRow L 0 0) (node L K x) (bridge L K x v) (v^2) := by
  have hu : v^2≤v := by nlinarith only [hv.1,hv.2]
  refine ⟨⟨sq_nonneg _,hu.trans hv.2⟩,rfl,?_,?_,?_,by simp [bridge,node,zeroRow,price,radius]⟩
  · simp only [bridge,node,zeroRow,height]
    ring
  · simp only [bridge,node,zeroRow,price]
    exact le_of_eq (by ring)
  simp only [bridge,node,zeroRow,radius,mul_zero,zero_add]
  exact mul_le_mul_of_nonneg_right hu hx

lemma bridge_ok (F : Valid c A) (hs : Star c A p)
    (hl : Admissible c A (zeroRow L 0 0)) (hl' : 0< slack (zeroRow L 0 0) p)
    (h : Admissible c A (node L K x)) (hh : 0< slack (node L K x) p)
    (hv : v∈Icc (0:ℝ) 1) : Stable c A p (bridge L K x v) := by
  have hm := bridge_mix L K (show 0≤x from h.hr) hv
  refine ⟨hm.compare F hl h,?_⟩
  intro e
  have he := hm.slack_bound hs.hr
  rw [e] at he
  have hp := mul_nonneg (sq_nonneg v) hh.le
  rcases hm.weight.2.eq_or_lt with eq|lt
  · rw [eq] at he
    linarith only [he,hh]
  linarith only [he,hp,mul_pos (sub_pos.mpr lt) hl']

end PL01.Family.Coin.Noise.Mean
