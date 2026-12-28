import Family.PerspectivePL
/-! One exact proximal step exceeding both endpoint factors. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Tilt
variable (K : Tilt)

def start : R2 := !₂[-K.w,1]
def finish : R2 := !₂[1-K.w,0]

theorem forward : K.prob.f.g K.start = K.w • (K.start-K.finish) := by
  ext i
  simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  fin_cases i
  · change -K.w = K.w*(-K.w-(1-K.w))
    ring
  · change K.l*1+K.b=K.w*(1-0)
    unfold b
    ring

theorem update : K.prob.Update K.w K.start K.finish := by
  have hx : K.start ∈ box := ⟨show -K.w ≤ 1 by linarith [K.hw],le_rfl⟩
  have hy : K.finish ∈ box := ⟨show 1-K.w ≤ 1 by linarith [K.hw],zero_le_one⟩
  apply Split.Update.of_sub K.hw.le hx hy
  intro z hz
  rw [K.forward,sub_self,inner_zero_left,add_zero]
  change K.val (1-K.w) 0 ≤ K.val (z 0) (z 1)
  simpa only [show K.val (1-K.w) 0 = 0 by simp [val]] using K.val_nn hz.1 (z 1)

theorem finish_value : 2*K.prob.F K.finish = (1-K.w)^2+K.b^2/K.p := by
  change 2*(K.smoothF (1-K.w) 0+K.val (1-K.w) 0) = _
  simpa using K.neg_equation (1-K.w) (le_refl (0:ℝ))

theorem start_value : 2*K.prob.F K.start = K.w^2+(K.b+K.p)^2/K.p+K.gap (-K.w) := by
  change 2*(K.smoothF (-K.w) 1+K.val (-K.w) 1) = _
  simpa only [one_pow,mul_one,neg_sq] using K.pos_equation (-K.w) zero_le_one

theorem saved : K.gap (-K.w) < 0 := by
  have hd := K.den_pos (show -K.w ≤ 1 by linarith [K.hw])
  unfold gap
  rw [sub_neg,div_lt_iff₀ hd]
  unfold c den
  linarith only [K.gain]

theorem positive : 0 < K.prob.F K.start := by
  have hp := K.hp
  have hb := K.bp
  have ha := K.val_nn (show -K.w ≤ 1 by linarith [K.hw]) 1
  have he : 0 < K.l/2+K.b := by unfold b; linarith [K.hwl,K.hw]
  change 0 < K.smoothF (-K.w) 1+K.val (-K.w) 1
  unfold smoothF
  linarith only [ha,he,sq_nonneg K.w,div_nonneg (sq_nonneg K.b) (by positivity : 0 ≤ 2*K.p)]

theorem strict (q : ℝ) (h₁ : 1-K.w=q*K.w) (h₂ : K.b=q*(K.b+K.p)) :
    q^2 * K.prob.F K.start < K.prob.F K.finish := by
  have hp := K.hp
  have hq : q ≠ 0 := by
    intro he
    rw [he,zero_mul] at h₁
    linarith [K.hw1]
  have h : 2*K.prob.F K.finish = q^2*(K.w^2+(K.b+K.p)^2/K.p) := by
    rw [K.finish_value,h₁]
    conv_lhs => rhs;arg 1;rw [h₂]
    ring
  linarith only [h,congrArg (q^2 * ·) K.start_value,
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hq) K.saved]

end Tilt

def sample : Tilt where
  p := 2/3
  l := 0
  w := 2/3
  C := 11/16
  t := 1/12
  hp := by norm_num
  h1 := by norm_num
  hl := by norm_num
  hlp := by norm_num
  hw := by norm_num
  hw1 := by norm_num
  hwl := by norm_num
  hC := by norm_num
  ht := by norm_num
  ht1 := by norm_num
  small := by norm_num
  gain := by norm_num

/-- The forward stepsize is 1/β = 3/2. Both endpoint quadratics give 1/4. -/
theorem example_ratio :
    ∃ (A : Split R2) (x y : R2),
      A.Data (2/3) 0 ∧ (∃ o ∈ A.D, A.F o = 0) ∧ A.Update (2/3) x y ∧
      0 < A.F x ∧ A.F y/A.F x = 152/605 ∧ (1/4:ℝ) < 152/605 := by
  refine ⟨sample.prob,sample.start,sample.finish,sample.data,⟨_,sample.min_zero⟩,
    sample.update,sample.positive,?_,by norm_num⟩
  rw [div_eq_iff sample.positive.ne']
  have hi := sample.finish_value
  have hj := sample.start_value
  norm_num [Tilt.gap,Tilt.den,Tilt.c,Tilt.b,sample] at hi hj ⊢
  linarith

end PL01.Family.PG
