import Family.Composite
/-! A tilted perspective term coupling two coordinates in a proximal step. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

abbrev R2 := EuclideanSpace ℝ (Fin 2)
def box : Set R2 := {x | x 0 ≤ 1 ∧ x 1 ≤ 1}

lemma box_cvx : Convex ℝ box := by
  intro x hx y hy u v hu hv he
  simp only [box,mem_ofPred_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  constructor
  · nlinarith only [he,mul_le_mul_of_nonneg_left hx.1 hu,mul_le_mul_of_nonneg_left hy.1 hv]
  · nlinarith only [he,mul_le_mul_of_nonneg_left hx.2 hu,mul_le_mul_of_nonneg_left hy.2 hv]

lemma box_closed : IsClosed box := by
  exact (isClosed_le (show Continuous (fun x : R2 => x 0) by fun_prop) continuous_const).inter
    (isClosed_le (show Continuous (fun x : R2 => x 1) by fun_prop) continuous_const)

lemma dot (x y : R2) : ⟪x,y⟫ = x 0*y 0+x 1*y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,mul_comm]

lemma norm2 (x : R2) : ‖x‖^2 = (x 0)^2+(x 1)^2 := by
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

structure Tilt where
  p : ℝ
  l : ℝ
  w : ℝ
  C : ℝ
  t : ℝ
  hp : 0 < p
  h1 : p < 1
  hl : -1 ≤ l
  hlp : l < p
  hw : 0 < w
  hw1 : w < 1
  hwl : l < w
  hC : p-l < C
  ht : 0 < t
  ht1 : t < 1
  small : (1+2*(w-l)+p)^2*C^2*t^2 ≤ 8*(1-p)*(w-l)*(C-(p-l))
  gain : C < (p-l)*(1+w*t)

namespace Tilt
variable (K : Tilt)

def b := K.w-K.l
def c := K.p-K.l
lemma bp : 0 < K.b := sub_pos.mpr K.hwl
lemma cp : 0 < K.c := sub_pos.mpr K.hlp
lemma Cp : 0 < K.C := lt_trans K.cp K.hC

def den (s : ℝ) := 1-K.t*s
lemma den_pos {s : ℝ} (h : s ≤ 1) : 0 < K.den s := by
  unfold den
  nlinarith [K.ht1,K.ht]

def smoothF (s u : ℝ) := s^2/2+K.l/2*u^2+K.b*u+K.b^2/(2*K.p)
def smoothG (x : R2) : R2 := !₂[x 0,K.l*x 1+K.b]

theorem lower (x y : R2) :
    K.smoothF (x 0) (x 1) + ⟪K.smoothG x,y-x⟫ + K.l/2*‖y-x‖^2 ≤ K.smoothF (y 0) (y 1) := by
  rw [dot,norm2]
  simp only [smoothF,smoothG,PiLp.sub_apply]
  change _ + (x 0 * _ + (K.l*x 1+K.b) * _) + _ ≤ _
  linarith only [mul_nonneg (sub_nonneg.mpr (K.hlp.trans K.h1).le) (sq_nonneg (y 0-x 0))]

theorem lip (x y : R2) : ‖K.smoothG x-K.smoothG y‖ ≤ ‖x-y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm2,norm2]
  simp only [PiLp.sub_apply]
  change (x 0-y 0)^2+(K.l*x 1+K.b-(K.l*y 1+K.b))^2 ≤ _
  have hh : 0 ≤ 1-K.l^2 := by nlinarith [K.hl,K.hlp,K.h1]
  linarith only [mul_nonneg hh (sq_nonneg (x 1-y 1))]

def smooth : Smooth R2 where
  f x := K.smoothF (x 0) (x 1)
  g := K.smoothG
  lip := K.lip
  grad x := by
    apply grad_of_lower (c := 1/2) (L := 1) (by norm_num) (by norm_num)
      (by simpa only [one_mul] using K.lip) _ x
    intro z u
    have hl := K.lower z (z+u)
    rw [add_sub_cancel_left] at hl
    linarith only [hl,mul_nonneg (show 0 ≤ K.l+1 by linarith [K.hl]) (sq_nonneg ‖u‖)]

def val (s u : ℝ) :=
  K.C / (2*K.den s) * max u 0 ^ 2 + K.c/2 * min u 0 ^ 2
def ds (s u : ℝ) := K.C*K.t/(2*K.den s^2) * max u 0 ^ 2
def du (s u : ℝ) := K.C/K.den s * max u 0 + K.c*min u 0
def slope (x : R2) : R2 := !₂[K.ds (x 0) (x 1),K.du (x 0) (x 1)]
def prob : Split R2 := ⟨K.smooth,box,fun x => K.val (x 0) (x 1)⟩

theorem val_nn {s : ℝ} (hs : s ≤ 1) (u : ℝ) : 0 ≤ K.val s u := by
  unfold val
  have h := K.den_pos hs
  have hc := K.cp
  have hC := K.Cp
  positivity

lemma plus_tangent {s r : ℝ} (hs : s ≤ 1) (hr : r ≤ 1) (u v : ℝ) :
    K.C/(2*K.den s) * max u 0^2 + K.ds s u * (r-s) +
    K.C/K.den s * max u 0 * (v-u) ≤ K.C/(2*K.den r) * max v 0^2 := by
  have h₁ := K.den_pos hs
  have h₂ := K.den_pos hr
  have hC := K.Cp
  rcases le_total u 0 with hu | hu
  · simp only [ds,max_eq_right hu,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,zero_mul,add_zero]
    positivity
  rw [max_eq_left hu,ds,max_eq_left hu]
  have ha := mul_nonneg (mul_nonneg hu (mul_pos h₁ h₂).le) (sub_nonneg.mpr (le_max_left v (0:ℝ)))
  apply le_of_mul_le_mul_left _ hC
  field_simp
  unfold den at *
  linarith only [sq_nonneg ((1-K.t*r)*u-(1-K.t*s)*max v 0),ha]

lemma neg_tangent (u v : ℝ) :
    K.c/2*min u 0^2 + K.c*min u 0*(v-u) ≤ K.c/2*min v 0^2 := by
  have hc := K.cp
  rcases le_total 0 u with hu | hu
  · simp only [min_eq_right hu,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,zero_mul,add_zero]
    positivity
  rw [min_eq_left hu]
  have h := mul_nonneg_of_nonpos_of_nonpos hu (sub_nonpos.mpr (min_le_left v (0:ℝ)))
  linarith only [mul_nonneg hc.le h,mul_nonneg hc.le (sq_nonneg (u-min v 0))]

theorem support {x : R2} (hx : x ∈ box) : K.prob.Sub x (K.slope x) := by
  intro y hy
  rw [dot]
  change K.val (x 0) (x 1)+(K.ds (x 0) (x 1)*(y 0-x 0)+K.du (x 0) (x 1)*(y 1-x 1)) ≤ K.val (y 0) (y 1)
  unfold val du
  change y ∈ box at hy
  linarith only [K.plus_tangent hx.1 hy.1 (x 1) (y 1),K.neg_tangent (x 1) (y 1)]

theorem cvx : ConvexOn ℝ box K.prob.r := by
  refine ⟨box_cvx,?_⟩
  intro x hx y hy u v hu hv he
  have hz := K.support (box_cvx hx hy hu hv he)
  let z := u • x + v • y
  have H : u * ⟪K.slope z,x-z⟫ + v * ⟪K.slope z,y-z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      smul_sub,smul_sub,show u • x-u • z+(v • y-v • z) = z - (u+v) • z by unfold z;module,
      he,one_smul,sub_self,inner_zero_right]
  have hh : u*K.prob.r z+v*K.prob.r z=K.prob.r z := by rw [← add_mul,he,one_mul]
  change K.prob.r z ≤ u * K.prob.r x + v * K.prob.r y
  unfold z at *
  linarith only [hh,H,mul_le_mul_of_nonneg_left (hz x hx) hu,mul_le_mul_of_nonneg_left (hz y hy) hv]

theorem closed : IsClosed K.prob.epi := by
  have he : K.prob.epi = {w : R2 × ℝ | w.1 ∈ box ∧
      K.C * max (w.1 1) 0 ^ 2 + K.c * K.den (w.1 0) * min (w.1 1) 0 ^ 2 ≤
      2 * K.den (w.1 0) * w.2} := by
    ext w
    change (w.1 ∈ box ∧ K.val (w.1 0) (w.1 1) ≤ w.2) ↔ (w.1 ∈ box ∧ _)
    refine and_congr_right fun hw => ?_
    have hd := K.den_pos hw.1
    unfold val
    field_simp
  rw [he]
  refine (box_closed.preimage continuous_fst).inter ?_
  exact isClosed_le (show Continuous (fun w : R2 × ℝ =>
    K.C * max (w.1 1) 0 ^ 2 + K.c * K.den (w.1 0) * min (w.1 1) 0 ^ 2) by unfold den;fun_prop)
    (show Continuous (fun w : R2 × ℝ => 2 * K.den (w.1 0) * w.2) by unfold den;fun_prop)

end Tilt
end PL01.Family.PG
