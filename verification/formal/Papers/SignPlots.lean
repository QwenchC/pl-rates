import Papers.BoxTest
/-! Paper IV §11. Numerator t and positive denominator u stand for ℓ=t/u.
C, J, H are the cleared signs scaled once more by u. The radial
endpoint expression includes one further factor u. -/
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Polys
open BoxProof Plot
def K (q y : ℝ) :=
  9+q*y*(8-y)
def W (q y : ℝ) :=
  1-q*y*y
def N (q y t u : ℝ) :=
  u-t*q*y*y
def slope (q y m : ℝ) :=
  q*(8-y)+9*m
def C (q y t u : ℝ) :=
  8*W q y*(K q y-(1+y)*(q*(8-2*y)))*N q y t u+t*W q y*(K q y)^2+
    24*q*y*(u-t)*(1+y)*K q y-64*q*(1+y)^2*N q y t u
def J (q y t u m : ℝ) :=
  8*(1+y)*slope q y m*W q y*N q y t u+(1-m*y)*C q y t u+
    (u-t)*m*y*W q y*(K q y)^2
def H (q y t u m : ℝ) :=
  J q y t u m+t*y*(W q y)^2*slope q y m*K q y
def base (q y m : ℝ) :=
  K q y-8*(1-m*y)
def ratio (q y t u : ℝ) :=
  (u-t*q)*K q y+t*q*(1+y)*base q y 1
def edge (q y t u : ℝ) :=
  3*H q y t u q*K q y-5*N q y t u*base q y q*W q y*(K q y)^2
def tip (q y t u : ℝ) :=
  3*H q y t u 1*(K q y*(u+t*q*y))-5*N q y t u*ratio q y t u*W q y*(K q y)^2
def back (q y k b : ℝ) :=
  (9-q*(8-y))*(1+q)*(8-k*y*y)*5-
    (9-q*y*(8-y))*(5*(1+q)-b*q*(1-y))*(8-k)

namespace Check
def K (q y : Plot) :=
  9+q*y*(8-y)
def W (q y : Plot) :=
  1-q*y*y
def N (q y t u : Plot) :=
  u-t*q*y*y
def slope (q y m : Plot) :=
  q*(8-y)+9*m
def C (q y t u : Plot) :=
  8*W q y*(K q y-(1+y)*(q*(8-2*y)))*N q y t u+t*W q y*(K q y)^2+
    24*q*y*(u-t)*(1+y)*K q y-64*q*(1+y)^2*N q y t u
def J (q y t u m : Plot) :=
  8*(1+y)*slope q y m*W q y*N q y t u+(1-m*y)*C q y t u+
    (u-t)*m*y*W q y*(K q y)^2
def H (q y t u m : Plot) :=
  J q y t u m+t*y*(W q y)^2*slope q y m*K q y
def base (q y m : Plot) :=
  K q y-8*(1-m*y)
def ratio (q y t u : Plot) :=
  (u-t*q)*K q y+t*q*(1+y)*base q y 1
def edge (q y t u : Plot) :=
  3*H q y t u q*K q y-5*N q y t u*base q y q*W q y*(K q y)^2
def tip (q y t u : Plot) :=
  3*H q y t u 1*(K q y*(u+t*q*y))-5*N q y t u*ratio q y t u*W q y*(K q y)^2
def back (q y k b : Plot) :=
  (9-q*(8-y))*(1+q)*(8-k*y*y)*5-
    (9-q*y*(8-y))*(5*(1+q)-b*q*(1-y))*(8-k)

def radix : Radix := ⟨128,10,4⟩
end Check

lemma closed {P : Plot} {g : Radix} (h : P.OK g) {F : ℝ → ℝ → ℝ → ℝ}
    (hf : ∀ x y z, P.val (x,y,z)=F x y z)
    {x y z : ℝ} (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1)
    (hc : Continuous (fun t : ℝ => F (t*x) (t*y) (t*z))) :
    0≤F x y z := by
  have ht : Tendsto (fun t : ℝ => F (t*x) (t*y) (t*z)) (𝓝[<] 1) (𝓝 (F x y z)) := by
    simpa only [one_mul] using (hc.continuousAt (x:=1)).continuousWithinAt (s:=Iio 1) |>.tendsto
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  rw [← hf]
  have hit (a : ℝ) (ha : a∈Icc (0:ℝ) 1) : t*a<1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right ht.1.le ha.2) ht.2
  exact (Plot.check (p:=(t*x,t*y,t*z))
    ⟨mul_nonneg ht.1.le hx.1,mul_nonneg ht.1.le hy.1,mul_nonneg ht.1.le hz.1⟩
    (hit x hx) (hit y hy) (hit z hz) h).1
end PL01.Family.PG.Polys
