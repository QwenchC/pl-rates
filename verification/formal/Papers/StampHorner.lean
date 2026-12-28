import Papers.NoiseCertified
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp
open Curve BoxProof
variable {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
def num : ℤ → Plot
  | .ofNat n => OfNat.ofNat n
  | .negSucc n => -(OfNat.ofNat (n+1) : Plot)

lemma num_val (z : ℤ) (p : Point) : (num z).val p=(z:ℝ) := by
  cases z <;> simp [num,Plot.numeral,Plot.neg,Int.cast_negSucc]

def poly (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::l => a+x*poly x l

def sumP (x : Plot) : List ℤ → Plot
  | [] => 0
  | a::l => num a+x*sumP x l

def grad (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | _::l => poly x l+x*grad x l

def dif (x y : Plot) : List ℤ → Plot
  | [] => 0
  | _::l => sumP y l+x*dif x y l

def quad (x y : Plot) : List ℤ → Plot
  | [] => 0
  | _::l => dif x y l+y*quad x y l

variable (A B : Plot) (p : Point)

lemma val_sum (l : List ℤ) : (sumP A l).val p=poly (A.val p) l := by
  induction l <;> simp_all only [sumP,poly,Plot.plus,Plot.times,Plot.numeral,Nat.cast_zero,num_val]

lemma val_dif (l : List ℤ) :
    (A.val p-B.val p)*(dif A B l).val p=poly (A.val p) l-poly (B.val p) l := by
  induction l with
  | nil => simp [dif,poly,Plot.numeral]
  | cons a l ih =>
    rw [dif,Plot.plus,Plot.times,val_sum,poly,poly]
    linear_combination A.val p*ih

lemma val_quad (l : List ℤ) :
    (A.val p-B.val p)*(quad A B l).val p=(dif A B l).val p-grad (B.val p) l := by
  induction l with
  | nil => simp [quad,dif,grad,Plot.numeral]
  | cons a l ih =>
    rw [quad,Plot.plus,Plot.times,grad]
    conv_rhs => rw [dif,Plot.plus,Plot.times,val_sum]
    linear_combination B.val p*ih

end PL01.Family.Coin.Noise.Stamp
