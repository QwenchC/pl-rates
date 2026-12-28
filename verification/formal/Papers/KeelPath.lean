import Papers.KeelWall
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}
variable {R : Schedule N}

omit [FiniteDimensional ℝ E] in
lemma full_gram (K : Models M G N) : Gram M G := by
  intro i j
  have e := K i.val (Nat.le_of_lt_succ i.isLt) j.val (Nat.le_of_lt_succ j.isLt)
  rwa [lift_val,spread_eq,spread_eq] at e

omit [FiniteDimensional ℝ E] in
theorem trail (hz : R.safe Z) (hi : i<N) (K : Models (R.mat Z) G N) :
    ∃ X,Saddle.Test G R.δ (√(2*R.ht i)) (gap i (R.plan Z) (R.mat Z)) X := by
  obtain ⟨A,hA,h₁⟩ := obtain_price hz hi
  exact (hA.exactTest (full_gram K) (sqrt_nonneg _)).mpr
    ((Real.sqrt_le_iff.mpr ⟨hA.tp.le,by linarith only [h₁]⟩))

lemma straightened (P : Submodule ℝ E) (x : E) : P.starProjection x∈P :=
  (P.orthogonalProjectionOnto x).2

lemma project_pair (hy : y∈P) (x : E) : ⟪y,P.starProjection x⟫=⟪y,x⟫ := by
  rw [←P.inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hy]

def projected (P : Submodule ℝ E) (δ : ℝ) (y : E) (X : ℝ → E) (t : ℝ) :=
  y+(δ^2)⁻¹ • P.starProjection (X t)

lemma project_speed (hd : 0<δ) (P : Submodule ℝ E) (y : E) (X : ℝ → E) (a b : ℝ) :
    ‖δ^2 • (projected P δ y X a-projected P δ y X b)‖≤‖X a-X b‖ := by
  rw [projected,projected,add_sub_add_left_eq_sub,←smul_sub,smul_inv_smul₀ (by positivity : δ^2≠0),
    ←map_sub]
  exact P.norm_starProjection_apply_le _

lemma project_eq (hd : 0<δ) (P : Submodule ℝ E) (y : E) (X : ℝ → E)
    (hu : u∈P) (t : ℝ) :
    δ^2*⟪u,projected P δ y X t⟫=δ^2*⟪u,y⟫+⟪u,X t⟫ := by
  rw [projected,inner_add_right,real_inner_smul_right,project_pair hu,mul_add,←mul_assoc,
    mul_inv_cancel₀ (by positivity : δ^2≠0),one_mul]

end PL01.Family.Coin.Fixed.Core.Star.Play
