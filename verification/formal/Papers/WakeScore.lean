import Papers.WakeExact
import Papers.WakeTouch
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : ι → E} {Z : E} {P : ℝ → E}

variable {T : ℝ} {H : Vec ι} {X : ℝ → E}
variable {N : Grid ι}

def slack (G : ι → E) (δ T : ℝ) (H : Vec ι) (τ : ℝ) (Y : E) (A : Jet ι) (i : ι) :=
  (δ^2*H i+⟪G i,Y⟫-T^2/2*(1-(A.t/τ)^2))/δ
def loss (G : ι → E) (N : Grid ι) (δ T : ℝ) (H : Vec ι) (τ : ℝ)
    (Y Z : E) (c : ℝ) (A : Jet ι) :=
  dotV (theta A) (slack G δ T H τ Y A) - (T/τ)^2*A.t/2*total A.first+charge N A/2+
    ⟪Z,Y⟫/δ+⟪Z,evalVec G A.path⟫+c*A.len
def score (G : ι → E) (N : Grid ι) (δ T : ℝ) (H : Vec ι) (τ : ℝ)
    (X : ℝ → E) (Z : E) (c : ℝ) (A : Jet ι) :=
  loss G N δ T H τ (X (A.t/τ)) Z c A

structure Trial (G : ι → E) (N : Grid ι) (δ T : ℝ) (H : Vec ι)
    (X : ℝ → E) (τ : ℝ) : Prop where
  gram : Gram N G
  test : Test G δ T H X
  scale : 0<δ
  nonneg : 0≤T
  time : 0<τ

namespace Trial
variable (K : Trial G N δ T H X τ)
include K
omit [DecidableEq ι] [Fintype ι] in
lemma nn (h₁ : 0≤A.t) (h₂ : A.t≤τ) (i : ι) :
    0≤ slack G δ T H τ (X (A.t/τ)) A i :=
  div_nonneg (sub_nonneg.mpr (K.test.paid _ ⟨div_nonneg h₁ K.time.le,
    (div_le_one K.time).mpr h₂⟩ i)) K.scale.le

omit [DecidableEq ι] [Fintype ι] in
lemma lc (a : ℝ) (ha : a∈Set.Icc (0:ℝ) 1) : ContinuousWithinAt X (Set.Icc 0 1) a := by
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ⟨ε/(T+1),by have := K.nonneg;positivity,?_⟩
  intro y hy h
  rw [dist_eq_norm,Real.norm_eq_abs,lt_div_iff₀ (by have := K.nonneg;positivity)] at h
  rw [dist_eq_norm]
  linarith only [K.test.lip y hy a ha,h,abs_nonneg (y-a)]

lemma fixed_d (Y : E) (i : ι) :
    HasDerivAt (fun t => slack G δ T H τ Y (fly M δ I A t) i)
      ((T/τ)^2*(fly M δ I A x).t*dilation M δ I A.t x) x := by
  have hu := K.scale
  have hv := K.time
  have hd := (((((time_d M δ I A x).div_const τ).pow 2).const_sub 1).const_mul (T^2/2)).const_sub
    (δ^2*H i+⟪G i,Y⟫)
  convert! hd.div_const δ using 1
  norm_num
  field_simp
end Trial

end PL01.Family.Coin.Fixed.Core.Saddle
