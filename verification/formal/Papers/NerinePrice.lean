import Papers.NerineData
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Oracle
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n i : ℕ} {q : Plan}

variable {A B P H C U V X : E}

lemma Ready.mean_le (g : Ready q) {x y z a b c : ℝ} (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ c) :
    q.mean x y z ≤ q.mean a b c :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx g.weights.1)
    (mul_le_mul_of_nonneg_left hy g.weights.2.1)) (mul_le_mul_of_nonneg_left hz g.βp)

lemma Ready.rest_le (g : Ready q) {x y a b : ℝ} (hx : x ≤ a) (hy : y ≤ b) :
    q.rest x y ≤ q.rest a b :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr g.L.2)) (mul_le_mul_of_nonneg_left hy g.L.1)

lemma charge_mean (g : Ready q) (x y z U V X : E) :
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

lemma price_le (g : Ready q) (A B P H U V X : E) (l j : ℝ) :
    q.price A B (q.mix U V X) P H l j ≤ ⟪A,A⟫/2+⟪B,B⟫+q.h*⟪A,B⟫+l+j+
      q.mean (charge U (Y₀ q A B)) (charge V (Y₁ q A B P)) (charge X (Y₁ q A B (P+H))) := by
  have h := charge_mean g (Y₀ q A B) (Y₁ q A B P) (Y₁ q A B (P+H)) U V X
  rw [←spread,spread_run,mean_run,charge,inner_add_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm A (q.mix U V X),real_inner_comm B (q.mix U V X)] at h
  unfold Plan.price
  linarith only [h]

variable [CompleteSpace E] {F : Smooth E}

namespace Sample
variable (r : Sample q F n A B P H U V X)
include r
lemma cost (g : Ready q) :
    q.price A B (q.mix U V X) P H (probeFee q F A) (finalFees q F A B P H) ≤
      F.f 0-raw q F A B P H := by
  apply (price_le g _ _ _ _ _ _ _ _ _).trans
  have h₀ := fee_cost r.a r.b r.u
  have h₁ := fee_cost r.a r.b r.v
  have h₂ := fee_cost r.a r.b r.x
  rw [←Y₀] at h₀
  rw [←Y₁] at h₁ h₂
  simp only [finalFees,raw,outputs,Plan.mean]
  apply le_of_eq
  linear_combination -(1-q.π')*h₀ - (q.π'-q.β)*h₁ - q.β*h₂

lemma middle :
    probeFee q F A-extra q F A-⟪P,B+q.d • A+P⟫=fee F 0 (q.siteT A) := by
  simp only [probeFee,extra,fee,r.a,r.b,r.t]
  simp only [Plan.siteT,zero_add,inner_add_left,
    inner_add_right,inner_sub_right,real_inner_smul_right]
  ring
end Sample

lemma finalFees_nn (g : Ready q) (m : Model q.D F) : 0 ≤ finalFees q F A B P H := by
  unfold finalFees outputs
  have h : q.mean 0 0 0=0 := by simp [Plan.mean]
  exact h.ge.trans (g.mean_le (m.fees g.hp _ _) (m.fees g.hp _ _) (m.fees g.hp _ _))

lemma initial (g : Ready q) (m : Model q.D F) (ha : negGrad F 0=A) :
    F.f A+‖A‖^2/2 ≤ F.f 0 := by
  have h := m.fees g.hp 0 A
  simp only [fee,credit,ha,zero_add,inner_sub_right,inner_add_right,
    real_inner_self_eq_norm_sq] at h
  linarith only [h,sq_nonneg ‖negGrad F A‖]

end PL01.Family.Coin.Seeds.Interval
