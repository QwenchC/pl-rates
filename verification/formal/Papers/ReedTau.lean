import Papers.ReedComparison
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}
variable {B : Seed p ℓ β L}
open Weave

/-! Paper IV equations (taudef), (ric) and (tauineq), with y in [-1,1]. -/

def normTau (B : Seed p ℓ β L) (T : ℝ → ℝ) (y : ℝ) := T (B.z*y)/B.z
def stop (B : Seed p ℓ β L) := B.z^2/Weave.ratio B
def starU (B : Seed p ℓ β L) (X : ℝ → ℝ) (y : ℝ) :=
  rwgt ℓ (B.z*y)*(Weave.ratio B*B.F (B.z*y)/B.z)+Weave.ratio B*B.S (B.z*y)*X y
def starC (B : Seed p ℓ β L) (X : ℝ → ℝ) (c y : ℝ) :=
  stop B*(X y-y)/(c-B.S (B.z*y))
def starJ (B : Seed p ℓ β L) (X : ℝ → ℝ) (y : ℝ) :=
  (1-B.z^2*y*X y)/(1-Weave.ratio B*y*B.S (B.z*y))

structure Certificate (B : Seed p ℓ β L) (c : ℝ) (X : ℝ → ℝ) : Prop where
  tip : X 1=2/(1+B.z^2)
  smooth : ∀ y∈Icc (-1:ℝ) 1,DifferentiableAt ℝ X y
  equation : ∀ y∈Icc (-1:ℝ) 1, w (B.z*y)*deriv X y =
    starU B X y*(starC B X c y-starJ B X y)+B.z^2*X y^2-p*rwgt ℓ (B.z*y)-
      3*B.z^2*y*(1-ℓ)*X y/n ℓ (B.z*y)
  low : ∀ y∈Icc (-1:ℝ) 1,max 0 y≤X y
  high : ∀ y∈Icc (-1:ℝ) 1,B.z^2*y*X y≤1
  ps : ∀ y∈Icc (-1:ℝ) 1,(1-ℓ)*rwgt ℓ (B.z*y)≤ starU B X y*(starC B X c y+starJ B X y)

lemma domain (B : Seed p ℓ β L) (hy : y∈Icc (-1:ℝ) 1) : B.z*y∈B.arcSet :=
  ⟨by simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left hy.1 B.run.hz.le,
    mul_le_of_le_one_right B.run.hz.le hy.2⟩

lemma tau_d (h : DifferentiableAt ℝ T (B.z*y)) :
    HasDerivAt (normTau B T) (deriv T (B.z*y)) y := by
  have hz := B.run.hz
  convert! (h.hasDerivAt.comp y ((hasDerivAt_id' y).const_mul B.z)).div_const B.z using 1
  field_simp

lemma stop_eq (B : Seed p ℓ β L) : stop B=B.z*B.v := by
  have hz := B.run.hz
  have hv := B.vp'
  rw [stop,Weave.ratio,lever]
  field_simp

lemma norm_U (B : Seed p ℓ β L) (T : ℝ → ℝ) (y : ℝ) :
    starU B (normTau B T) y=B.U T (B.z*y)/B.v := by
  have hz := B.run.hz
  have hv := B.vp'
  rw [starU,normTau,U,rv,Weave.ratio,lever]
  field_simp

lemma norm_C (B : Seed p ℓ β L) (T : ℝ → ℝ) (c y : ℝ) :
    starC B (normTau B T) c y=B.v*B.back T c (B.z*y) := by
  have hz := B.run.hz
  rw [starC,stop_eq,normTau,Seed.back,←mul_div_assoc]
  congr 1
  field_simp

lemma norm_J (B : Seed p ℓ β L) (T : ℝ → ℝ) (y : ℝ) :
    starJ B (normTau B T) y=B.v*B.j T (B.z*y) := by
  have hz := B.run.hz
  have hv := B.vp'
  have he : 1-Weave.ratio B*y*B.S (B.z*y)=(B.v-B.z*y*B.S (B.z*y))/B.v := by
    rw [Weave.ratio,lever]
    field_simp
  rw [starJ,he,div_div_eq_mul_div,Seed.j,←mul_div_assoc]
  congr 1
  rw [normTau]
  field_simp

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
