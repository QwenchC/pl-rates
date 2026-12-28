import Papers.SailMatrix
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}

def diag (U : Vec ι) : Grid ι := fun i j => if i=j then (U i)⁻¹ else 0

omit [Fintype ι] in
lemma part_diag (U : Vec ι) (I : Finset ι) :
    part (diag U) I=Matrix.diagonal (fun i => if i∈I then (U i)⁻¹ else 1) := by
  ext i j
  simp only [part,diag,Matrix.of_apply,Matrix.diagonal_apply]
  split_ifs <;> rfl

lemma regular_diag (hu : ∀ i, 0<U i) (I : Finset ι) :
    regular (diag U) I := by
  rw [regular,part_diag,Matrix.det_diagonal]
  exact ne_of_gt (prod_pos fun i _ => by split <;> first | exact inv_pos.mpr (hu _) | exact one_pos)

lemma act_diag (U V : Vec ι) (i : ι) : act (diag U) V i=(U i)⁻¹*V i := by
  simp [act,diag,ite_mul]

lemma coef_diag (hu : ∀ i, 0<U i) (I : Finset ι) :
    coef (diag U) I=fun i => if i∈I then U i else 0 := by
  apply (regular_diag hu I).unique
  · intro i hi
    rw [act_diag,ite_eq_left hi,inv_mul_cancel₀ (hu i).ne']
  intro i hi
  exact ite_eq_right hi

lemma weight_diag (hu : ∀ i, 0<U i) (I : Finset ι) :
    weightI (diag U) I=∑ i∈I,U i := by
  simp [weightI,total,coef_diag hu]

lemma mass_diag (hu : ∀ i, 0<U i) : mass (diag U)=total U :=
  weight_diag hu _

lemma act_diag_coef (hu : ∀ i, 0<U i) (hi : i∉I) :
    act (diag U) (coef (diag U) I) i=0 := by
  simp only [act_diag,coef_diag hu,ite_eq_right hi,mul_zero]

lemma weight_diag_lt (hu : ∀ i, 0<U i) (hi : I≠Finset.univ) :
    weightI (diag U) I< mass (diag U) := by
  rw [mass_diag hu,weightI,total,total,coef_diag hu]
  have he : ∃ i, i∉I := by
    by_contra! h
    exact hi (Finset.ext fun j => iff_of_true (h j) (mem_univ _))
  obtain ⟨i,h⟩ := he
  exact sum_lt_sum (fun j _ => by split <;> first | exact le_rfl | exact (hu _).le)
    ⟨i,mem_univ i,by simp only [ite_eq_right h];exact hu i⟩

end PL01.Family.Coin.Fixed.Core.Saddle
