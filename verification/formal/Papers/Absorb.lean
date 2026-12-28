import Papers.Gate
/-! Absorb horizontal and mixed increments into the two curvature margins. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q : ℝ} 
variable {K L : ℝ}
variable {σ ε : ℝ}

lemma absorb {w g u v : ℝ} (hd : d ∈ Ioc (0:ℝ) 1) (hK : 0 < K)
    (hk : 32*K*R^2 ≤ d^2) (hε : ε ∈ Icc (0:ℝ) 1) (hw : 0 ≤ w)
    (hg : g^2 ≤ 2*K*w) :
    ε*(K/2*u^2)*R^2 + ε*(g*u)*(2*R*v) ≤ d/2*(u^2+ε*w*v^2) := by
  have h1 : ε*K*R^2 ≤ d/2 := by
    have h := mul_le_mul_of_nonneg_right hε.2 (mul_nonneg hK.le (sq_nonneg R))
    nlinarith only [h,hk,hd.1,hd.2]
  have h2 : 4*R^2*ε^2*g^2 ≤ d^2/4*ε*w := by
    have hε' := hε.1
    have h3 : ε^2 ≤ ε := by nlinarith [hε.2]
    linarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ 4*R^2*ε^2 by positivity),
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ R^2*K*w by positivity),
      mul_le_mul_of_nonneg_right hk (mul_nonneg hε' hw)]
  have ht := sq_nonneg (d*u/2-2*R*ε*g*v)
  have h4 : ε*(g*u)*(2*R*v) ≤ d/4*(u^2+ε*w*v^2) := by
    apply le_of_mul_le_mul_left _ hd.1
    linarith only [ht,mul_le_mul_of_nonneg_right h2 (sq_nonneg v)]
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg u),h4,
    mul_nonneg (mul_nonneg (mul_nonneg hd.1.le hε.1) hw) (sq_nonneg v)]

lemma absorb_error {a a' A A' b u v g : ℝ} (hd : d ∈ Ioc (0:ℝ) 1) (hK : 0 < K)
    (hk : 32*K*R^2 ≤ d^2) (hε : ε ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a)
    (hg : g^2 ≤ 2*K*a)
    (hh : |a'-a-b| ≤ K/2*u^2) (hb : |b| ≤ g*u)
    (hA : |A'| ≤ R^2) (hAA : |A'-A| ≤ 2*R*v) :
    |ε*(a'-a)*A'-ε*b*A| ≤ d/2*(u^2+ε*a*v^2) := by
  have h := absorb (u:=u) (v:=v) hd hK hk hε ha hg
  rw [show ε*(a'-a)*A'-ε*b*A=ε*(a'-a-b)*A'+ε*b*(A'-A) by ring]
  apply le_trans (abs_add_le _ _)
  simp only [abs_mul,abs_of_nonneg hε.1]
  apply le_trans _ h
  exact add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hh hε.1) hA (abs_nonneg _)
      (mul_nonneg hε.1 ((abs_nonneg _).trans hh)))
    (mul_le_mul (mul_le_mul_of_nonneg_left hb hε.1) hAA (abs_nonneg _)
      (mul_nonneg hε.1 ((abs_nonneg _).trans hb)))

end PL01.Family.Ties
