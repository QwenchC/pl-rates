import Papers.Gain
import Family.Perspective
/-! Paper IV. Mean value inequalities with a single exceptional parameter.
The fan need not have an angle limit at zero. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}


lemma across_zero {f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ t : ℝ, t ≠ 0 → ∃ d : ℝ, HasDerivAt f d t ∧ b<d)
    (hu : u<v) : b*(v-u)<f v-f u := by
  have aux {x y : ℝ} (h : x<y) (h0 : 0 ≤ x ∨ y ≤ 0) :
      b*(y-x) < f y-f x := by
    have hn {t : ℝ} (ht : t ∈ Ioo x y) : t ≠ 0 := by
      rcases h0 with he|he
      · exact (he.trans_lt ht.1).ne'
      · exact (ht.2.trans_le he).ne
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f h hc.continuousOn (fun t ht =>
      (hd t (hn ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
    obtain ⟨d,h1,h2⟩ := hd t (hn ht)
    rw [h1.deriv] at he
    exact (lt_div_iff₀ (sub_pos.mpr h)).mp (h2.trans_eq he)
  by_cases hz : 0 ≤ u ∨ v ≤ 0
  · exact aux hu hz
  push Not at hz
  linarith only [aux hz.1 (Or.inr le_rfl),aux hz.2 (Or.inl le_rfl)]

/-- Parameters on the full real line. T is the primitive U₀. -/
structure Motion (ℓ p K k : ℝ) where
  curve : Curvature ℓ K
  low : ℓ < p
  hp : 0 < p
  hi : p < 1
  hk : 0 < k
  eqn : (1-p)*k^2=p-ℓ
  angle : ℝ → ℝ
  rad : ℝ → ℝ
  W : ℝ → ℝ
  R : ℝ → ℝ
  T : ℝ → ℝ
  small : ∀ t, Ray ℓ (angle t) (rad t)
  height : ∀ t, ℓ*T t=W t*rad t-(p-ℓ)*t
  rc : Continuous R
  tc : Continuous T
  wc : Continuous (fun t => W t*rad t)
  dr : ∀ t, t≠0 → HasDerivAt R (-(1-p)*angle t) t
  dt : ∀ t, t≠0 → HasDerivAt T (1-p*theta (angle t) (rad t)) t
  dw : ∀ t, t≠0 → HasDerivAt (fun t => W t*rad t) (p*rad t) t

namespace Motion
variable (M : Motion ℓ p K k)
def X (t : ℝ) := M.angle t*M.W t - M.R t
def U (t : ℝ) := (M.T t + theta (M.angle t) (M.rad t)*M.W t)/k
def disp (P : R2) (t : ℝ) := P 0-M.X t
def stationary (P : R2) (t : ℝ) : Prop :=
  k*(P 1-M.U t)=M.angle t*M.disp P t
def grad (P : R2) (t : ℝ) : R2 := !₂[P 0+M.R t,ℓ*P 1+(1-p)*k*t]
def primitive (b e A t : ℝ) :=
  M.T t+ratio b e A*(M.W t*M.rad t)+b*M.R t

lemma bound_R (hu : u<v) : |M.R v-M.R u| < (1-p)*(v-u) := by
  have hp := sub_pos.mpr M.hi
  have hlo : -(1-p)*(v-u)<M.R v-M.R u := by
    apply across_zero M.rc _ hu
    intro t ht
    exact ⟨_,M.dr t ht,by nlinarith only [mul_lt_mul_of_pos_left (M.small t).lt hp]⟩
  have hhi : -(1-p)*(v-u)< -M.R v- -M.R u := by
    apply across_zero M.rc.neg _ hu
    intro t ht
    exact ⟨_,(M.dr t ht).neg,by
      nlinarith only [mul_lt_mul_of_pos_left (M.small t).neg.lt hp]⟩
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

lemma primitive_bound (L : Lens ℓ K b e A) (hu : u<v) :
    K*|e| *(v-u)< M.primitive b e A v-M.primitive b e A u := by
  apply across_zero ((M.tc.add (continuous_const.mul M.wc)).add (continuous_const.mul M.rc)) _ hu
  intro t ht
  refine ⟨_,((M.dt t ht).fun_add ((M.dw t ht).const_mul (ratio b e A))).fun_add
    ((M.dr t ht).const_mul b),?_⟩
  have h := L.margin M.hp M.hi (M.small t)
  unfold gain at h
  unfold theta
  linarith only [h]

end Motion

end PL01.Family.PG.Fan
