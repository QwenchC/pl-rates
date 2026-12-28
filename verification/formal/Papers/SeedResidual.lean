import Papers.SeedMidpoint
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Seeds
open Oracle
variable {q : Plan} {F : Smooth E} {A B P H C U V X : E}

def weight (a b c : ℝ) := |a|+1.415*|b|+3.04*|c|
def d₀ (q : Plan) (c : Core) (G : ℝ) :=
  |q.pureTerm G-c.aa| *2.415^2+weight (q.ah-c.ah) q.bh q.ch*q.width+
    |q.hh| *q.width^2+q.t*q.extra₀+q.k*q.D*2.208
def d₁ (q : Plan) (c : Core) :=
  weight (q.ap-c.ap) (q.bp-c.bp) q.cp+|q.ph| *q.width+q.t*q.extra₁
def d₂ (q : Plan) := |q.pp-(1-q.a)/2|

omit [CompleteSpace E]
lemma mixed (x y : E) (a b c : ℝ) (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ c) :
    -(|a| *b*c) ≤ a*⟪x,y⟫ := by
  rw [neg_le]
  apply (neg_le_abs _).trans
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))) (abs_nonneg _)

lemma trio (a b c : ℝ) (hB : ‖B‖ ≤ 1.415*‖A‖) (hC : ‖C‖ ≤ 3.04*‖A‖)
    {r : ℝ} (hP : ‖P‖ ≤ r) :
    -(weight a b c*‖A‖*r) ≤ a*⟪A,P⟫+b*⟪B,P⟫+c*⟪C,P⟫ := by
  unfold weight
  linarith only [mixed A P a _ _ le_rfl hP,mixed B P b _ _ hB hP,mixed C P c _ _ hC hP]

lemma square_charge (a : ℝ) {r : ℝ} (hx : ‖X‖ ≤ r) :
    -(|a| *r^2) ≤ a*‖X‖^2 := by
  simpa only [mul_assoc,←sq,real_inner_self_eq_norm_sq] using mixed X X a _ _ hx hx

set_option maxHeartbeats 900000 in
lemma errors (q : Plan) (c : Core) (G e : ℝ)
    (hB : ‖B‖ ≤ 1.415*‖A‖) (hC : ‖C‖ ≤ 3.04*‖A‖) (hH : ‖H‖ ≤ q.width*‖A‖) (P : E) :
    c.keep q A B P H e + q.t*(q.extra₀*‖A‖^2+q.extra₁*‖A‖*‖P‖)+q.k*q.D*2.208*‖A‖^2 ≤
      q.residual G A B C P H e+d₀ q c G*‖A‖^2+d₁ q c*‖A‖*‖P‖+d₂ q*‖P‖^2 := by
  have hu : ‖A-B‖ ≤ 2.415*‖A‖ := by linarith only [hB,norm_sub_le A B]
  have hh := square_charge (-q.hh) hH
  have hp := mixed P H (-q.ph) _ _ le_rfl hH
  rw [abs_neg] at hh hp
  unfold Core.keep Plan.residual d₀ d₁ d₂
  linarith only [square_charge (q.pureTerm G-c.aa) hu,
    square_charge (q.pp-(1-q.a)/2) (le_refl ‖P‖),hh,hp,
    trio (q.ap-c.ap) (q.bp-c.bp) q.cp hB hC (le_refl ‖P‖),
    trio (q.ah-c.ah) q.bh q.ch hB hC hH]

end Coin.Seeds
end PL01.Family
