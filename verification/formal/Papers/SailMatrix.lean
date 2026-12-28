import Papers.SailSmooth
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Vec (ι : Type*) := ι → ℝ
abbrev Grid (ι : Type*) := ι → ι → ℝ

def act (M : Grid ι) (v : Vec ι) (i : ι) := ∑ j, M i j*v j
def total (v : Vec ι) := ∑ i, v i
def form (M : Grid ι) (v w : Vec ι) := ∑ i, v i*act M w i
def symm (M : Grid ι) := ∀ i j, M i j=M j i
def part (M : Grid ι) (I : Finset ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i∈I then M i j else if i=j then 1 else 0
def rhs (I : Finset ι) : Vec ι := fun i => if i∈I then 1 else 0
def coef (M : Grid ι) (I : Finset ι) : Vec ι :=
  (part M I).det⁻¹ • (part M I).cramer (rhs I)
def weightI (M : Grid ι) (I : Finset ι) := total (coef M I)
def mass (M : Grid ι) := weightI M univ
def speed (M : Grid ι) := 1/√(mass M)
def regular (M : Grid ι) (I : Finset ι) := (part M I).det≠0

variable {M : Grid ι} {I : Finset ι} {i : ι}
lemma part_apply (M : Grid ι) (I : Finset ι) (v : Vec ι) (i : ι) :
    (part M I).mulVec v i=if i∈I then act M v i else v i := by
  by_cases h : i∈I
  · simp [part,Matrix.mulVec,dotProduct,h,act]
  simp [part,Matrix.mulVec,dotProduct,h,ite_mul]

lemma regular.solve (h : regular M I) : (part M I).mulVec (coef M I)=rhs I := by
  rw [coef,Matrix.mulVec_smul,Matrix.mulVec_cramer,inv_smul_smul₀ h]

lemma regular.active (h : regular M I) (hi : i∈I) : act M (coef M I) i=1 := by
  simpa only [part_apply,ite_eq_left hi,rhs] using congrFun h.solve i

lemma regular.absent (h : regular M I) (hi : i∉I) : coef M I i=0 := by
  simpa only [part_apply,ite_eq_right hi,rhs] using congrFun h.solve i

lemma regular.unique (h : regular M I) (v : Vec ι) (hv : ∀ i ∈ I, act M v i=1)
    (hz : ∀ i ∉ I, v i=0) : coef M I=v := by
  have hu : IsUnit (part M I) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  apply (Matrix.mulVec_injective_iff_isUnit.mpr hu)
  rw [h.solve]
  funext i
  rw [part_apply,rhs]
  split
  · exact (hv i ‹_›).symm
  exact (hz i ‹_›).symm

end PL01.Family.Coin.Fixed.Core.Saddle
