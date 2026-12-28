import Papers.LaurelSize
import Papers.LaurelIdentity
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Finset
variable {N i j k : ℕ} {δ x y a b e t : ℝ} {p q : Ix N} {D M W : Mat N}
  {A : Jet (Ix N)} {h : ℕ → ℝ}
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E}
open Interp

def linear (U M : Mat N) := ∑ i,∑ j,U i j*M i j
def residual (m : Mass N) (D W : Mat N) :=
  ∑ i,∑ j,|m.coef D i j-W i j| *radius i.val*radius j.val

theorem discrepancy (hd : 0 < δ) (h : Fixed.State F δ) (hw : Modest D) (m : Mass N) (W : Mat N) :
    δ^2*(linear W (record F D)-m.cost D (record F D)) ≤ residual m D W := by
  unfold linear Mass.cost residual
  rw [←sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [←sum_sub_distrib,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [←sub_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg δ))
  rw [abs_mul,abs_sub_comm,mul_left_comm]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (gram_bound hd h hw i j) (abs_nonneg (m.coef D i j-W i j))

def endpoint (δ x : ℝ) (A : Jet (Ix N)) := 1-δ^2*earn x A

lemma Dual.assess (d : Dual p δ x A) (h : Fixed.State F δ) (hw : Modest D)
    {t : ℝ} (hp : residual (prices p δ x A) D W ≤ t) :
    δ^2*output F (absolute (lift D)) N+
      δ^2*(slackSum p δ x A F D+linear W (record F D)) ≤ endpoint δ x A+t := by
  have ht := (discrepancy d.scale h hw (prices p δ x A) W).trans hp
  have hi := congrArg (fun z => δ^2*z) (d.identity h D)
  unfold endpoint
  linarith only [ht,hi,h.norm]

lemma Dual.single (d : Dual p δ x A) (hp : y=δ^2/(1+δ^2))
    (hw : Modest D) (hF : ConvexPL y F) (hf : F.f 0=1)
    (ht : endpoint δ x A+residual (prices p δ x A) D 0 ≤ t) :
    output F (absolute (lift D)) N ≤ t := by
  have h := prepare d.scale hp hF hf
  have he := (d.assess h hw (W:=0) le_rfl).trans ht
  simp only [scaled_out,mul_div_cancel₀ _ (pow_ne_zero 2 d.scale.ne'),linear,
    Pi.zero_apply,zero_mul,sum_const_zero,add_zero] at he
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (d.slack_nn h D))) he

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
