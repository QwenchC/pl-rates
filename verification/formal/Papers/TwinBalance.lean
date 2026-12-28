import Papers.TwinDiagonal
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {R : Couple N p.val} {S : Device N i}

def flatFee (p : Ix N) (R : Couple N p.val) (t : ℝ) :=
  form (exchange p) (R.rates t) (R.rates t)/(2*Saddle.mass (R.mat t)^2)
def plain (p : Ix N) (R : Couple N p.val) (t : ℝ) :=
  weight N+earn (R.block t)/2*flatFee p R t-
    Saddle.mass (R.mat t)*rowCost p (R.scheme t) (R.mat t)
def difference (p : Ix N) (M D : Mat N) :=
  1+tally D p-Saddle.mass M*rowCost p D M

namespace EvenPair
variable (D₀ : EvenPair p i)
include D₀
lemma flat_zero (R : Couple N p.val) : flatFee p R 0=0 := by
  rw [flatFee,R.weights0,←drift,D₀.tangent,zero_div]
lemma plain_zero (R : Couple N p.val) : plain p R 0=0 := by
  rw [plain,D₀.flat_zero,R.matrix0,R.table0,mass_seed R.npos,Couple.cost_origin p D₀.top]
  ring

lemma flat_deriv (R : Couple N p.val) : HasDerivAt (flatFee p R)
    (2*(-drift R.slope-weight N*revise R.slope p)/weight N) 0 := by
  have e := form_d (exchange p) R.w_d
  have hw := R.hw
  have hn : 2*Saddle.mass (R.mat 0)^2≠0 := by rw [R.matrix0,mass_seed R.npos];norm_num
  convert! e.div ((R.mu_d.pow 2).const_mul 2) hn using 1
  simp only [Pi.pow_apply,R.matrix0,R.weights0,mass_seed R.npos,
    (exchange_symm p).flip (share N) (revise R.slope)]
  rw [show form (exchange p) (share N) (share N)=0 from D₀.tangent,
    D₀.sum_action,revise_sum]
  norm_num
  ring

lemma plain_deriv (R : Couple N p.val) :
    HasDerivAt (plain p R) (-edgeRate N p.val*widthL p/2) 0 := by
  have h := (earn_cda R.analytic).differentiableAt (by simp)
  have f := ((h.hasDerivAt.div_const 2).mul (D₀.flat_deriv R)).const_add (weight N)
  have g := R.mu_d.mul (R.cost_deriv p D₀.top)
  have hw := R.hw
  convert! f.sub g using 1
  simp only [D₀.flat_zero,R.initial_eq,earn_ref R.npos,R.matrix0,mass_seed R.npos,
    R.table0,Couple.cost_origin p D₀.top,mul_zero,zero_add]
  field_simp
  linarith only [R.rate_row p D₀.top]

lemma formula (R : Couple N p.val) (h : Point p.val δ (R.block δ) (R.row δ)) :
    difference p (R.mat δ) (R.scheme δ) =
      plain p R δ+earn (R.block δ)/2*(
        δ^2*debitAt p.val (R.scheme δ) (exchange p)+
        Saddle.bound δ (R.row δ) (exchange p) (gap p.val (R.scheme δ) (exchange p))-flatFee p R δ) := by
  have e := h.all D₀.inside.le (exchange_symm p)
  rw [D₀.score,cost,tariff] at e
  unfold difference plain
  unfold Couple.scheme
  rw [earn]
  linear_combination e/2 + D₀.count
end EvenPair

end PL01.Family.Coin.Fixed.Core.Star
