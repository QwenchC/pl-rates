import Papers.StampWall067
import Papers.StampWall094
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Price
variable {i j h : ℚ} {x y u v w z t b s c : ℝ} {A : Plan} {R : Ray}

def term (r : Row) := r.p+β*r.r^2

def err (z : ℝ) := a*X*√(Y^2+z^2*X^2)-a*X*Y

def expense (z h d : ℝ) := β*z*h^2-(1+z)*h+h*d/2

def addOn (f σ z h d : ℝ) := (1+z)*f+σ*expense z h d

def trail (j : ℚ) (v h : ℝ) (s : Row) :=
  term s+(1+(j:ℝ))*s.l+(1+(j:ℝ))*(j:ℝ)*s.e+((1-a)*v-h)/(2*v)*s.r^2

structure Market where
  row : ℚ → Row
  U : ℝ
  V : ℝ
  fee : ℝ
  σ : ℝ
  nn : 0≤V
  pos : ∀ i∈Ioc (0:ℚ) 1,0≤(row i).l ∧ 0≤(row i).e
  floor : ∀ i∈Ioc (0:ℚ) 1,U*(i:ℝ)-V*err i ≤ term (row i)
  cross : ∀ i∈Ioc (0:ℚ) 1,∀ j∈Ioc (0:ℚ) 1,Cross i j (row i) (row j)
  far : ∀ j∈Ioc (0:ℚ) 1,∀ v>0,∀ h∈Icc (0:ℚ) (1/2),
    trail j v h (row j) ≤ addOn fee σ j h v

lemma err_eq (z : ℝ) :
    (a*X*√(Y^2+z^2*X^2))^2=(a*X*Y)^2+M^2*z^2 := by
  have he : a*X^2=M := by rw [X,sq_sqrt (div_pos mp ap).le,mul_div_cancel₀ _ ap.ne']
  rw [mul_pow,sq_sqrt (by positivity)]
  linear_combination (M+a*X^2)*z^2*he

lemma as_term {B : Row} (hs : Target t x 0 i B) :
    M*x*(i:ℝ)-t*err i≤ term B := by
  have he : a*X^2=M := by rw [X,sq_sqrt (div_pos mp ap).le,mul_div_cancel₀ _ ap.ne']
  unfold Target at hs
  unfold err term
  linear_combination hs-(i:ℝ)*x*he

end PL01.Family.Coin.Noise.Price
