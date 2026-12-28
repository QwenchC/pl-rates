import Papers.SeedPlan
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Seeds
open Oracle
variable {q : Plan} {F : Smooth E} {A B P H C U V X : E}

omit [CompleteSpace E]

def charge (x y : E) := ⟪x,x⟫/2+⟪x,y⟫
lemma charge_tangent (x y z : E) :
    ⟪x+y,z⟫-(⟪z,z⟫+⟪y,y⟫)/2 ≤ charge x y := by
  have h := sq_nonneg ‖x+y-z‖
  rw [←real_inner_self_eq_norm_sq] at h
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_comm x y,
    real_inner_comm x z,
    real_inner_comm y z] at h
  rw [charge,inner_add_left]
  linarith only [h]

lemma Good.mean_le (g : Good q) {x y z a b c : ℝ} (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ c) :
    q.mean x y z ≤ q.mean a b c :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx g.weights.1)
    (mul_le_mul_of_nonneg_left hy g.weights.2.1)) (mul_le_mul_of_nonneg_left hz g.βp)

lemma Good.rest_le (g : Good q) {x y a b : ℝ} (hx : x ≤ a) (hy : y ≤ b) :
    q.rest x y ≤ q.rest a b :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr g.L.2)) (mul_le_mul_of_nonneg_left hy g.L.1)

lemma charge_mean (g : Good q) (x y z U V X : E) :
    charge (q.mix U V X) (q.mix x y z) -
    (q.mean ⟪x,x⟫ ⟪y,y⟫ ⟪z,z⟫-⟪q.mix x y z,q.mix x y z⟫)/2 ≤
    q.mean (charge U x) (charge V y) (charge X z) := by
  let W := q.mix U V X+q.mix x y z
  apply le_trans _ (g.mean_le (charge_tangent _ _ W)
    (charge_tangent _ _ W) (charge_tangent _ _ W))
  have he : charge (q.mix U V X) (q.mix x y z)+⟪q.mix x y z,q.mix x y z⟫/2 =
      ⟪W,W⟫-⟪W,W⟫/2 := by
    simp only [charge,W,inner_add_left,inner_add_right,
      real_inner_comm (q.mix U V X) (q.mix x y z)]
    ring
  have hj : ⟪W,W⟫=q.mean ⟪U+x,W⟫ ⟪V+y,W⟫ ⟪X+z,W⟫ := by
    change ⟪q.mix U V X+q.mix x y z,W⟫=_
    simp only [Plan.mix,Plan.mean,inner_add_left,real_inner_smul_left]
    ring
  simp only [Plan.mean,inner_add_left] at hj
  unfold Plan.mean
  simp only [inner_add_left]
  linarith only [hj,he]

end Coin.Seeds
end PL01.Family
