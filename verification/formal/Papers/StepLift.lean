import Papers.StepGrow
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

variable {R : Constants N}

omit [FiniteDimensional ℝ E] in
lemma lift_wall (h : r-⟪U,Y⟫ ≤ -bill A i) :
    Wall δ (U,r) (δ • Y) ≤ liftH δ A i := by
  simp only [Wall,liftH,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg δ)]

omit [FiniteDimensional ℝ E] in
lemma Data.feasible (h : Data R P G T Z A τ n) (d : Scale R δ A) (hi : i≤ n) :
    (δ • T i,liftH δ A i)∈region δ P (walls A G T n) := by
  have hx := d.floor (hi.trans_lt h.age)
  refine ⟨P.smul_mem _ (h.tip _ hi),⟨le_trans (by norm_num : (0:ℝ)≤1/2) hx.1,hx.2⟩,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  exact lift_wall (sub_nonneg.mp (h.signs _ hi _ hj))

omit [FiniteDimensional ℝ E] in
lemma lift_eq (A δ : ℝ) (G T : ℕ → E) (i : ℕ) :
    liftH δ A i=1+δ^2*offset A G T i-δ^2*⟪G i,T i⟫ := by
  unfold offset liftH;ring


namespace Near
variable {C D : Sheet E δ}
variable (h₀ : Near R C M W G T Z A τ k l n) (d : Scale R δ A)
include h₀

include d in
lemma tall : Tall C M A n := by
  refine ⟨?_,?_⟩
  · rw [h₀.zero]
    exact height_le d.Ap (Nat.zero_le _) _
  intro i hi
  rw [h₀.opt _ hi]
  exact height_le d.Ap hi _

lemma input (a₀ : NextAxis C M V e k l n)
    (hz : ‖Z‖≤1) (hq : q∈C.P) (hs : ‖q‖ ≤ R.η) : Input R C.P Z q e :=
  ⟨h₀.data.z,hz,hq,hs,a₀.perp,a₀.norm⟩

include d in
lemma tilt (a₀ : NextAxis C M V e k l n) (hq : q ∈ C.P) (hs : ‖q‖≤R.η) :
    Input R C.P Z q e :=
  h₀.input a₀ (d.cap_norm h₀.data.age h₀.data.mass) hq hs

end Near

end PL01.Family.Coin.Fixed.Core.Steps
