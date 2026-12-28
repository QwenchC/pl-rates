import Papers.BasilRun
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval.Uniform
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Trails
variable {q : Plan} {j : Jet} {a K η p : ℝ}
open Relative
open Table
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {g : E → E} {L μ z l : ℝ} {x₀ : E}

namespace Given
variable (B : Given f g L μ z)
lemma lift_loss (hl : 0 < l) (he : l^2=(f x₀-z)/L) (hx : z < f x₀) (q : Plan) (n : ℕ) :
    uniformLoss q f g L z x₀=(f x₀-z)*continuousLoss q (B.model x₀ hl) ∧
    gridLoss q f g L z x₀ n=(f x₀-z)*finiteLoss q (B.model x₀ hl) n := by
  simp only [uniformLoss,gridLoss,B.branch hl he hx,continuousLoss,finiteLoss,intervalScore,
    intervalIntegral.integral_const_mul,avg_mul,Plan.mean]
  constructor <;> ring

include B
theorem actual (hp : 0 < μ/L) (hl : μ/L ≤ 1/1000000) (x₀ : E) :
    uniformLoss (sample (μ/L)) f g L z x₀ ≤ rate (μ/L)*(f x₀-z) ∧
    gridLoss (sample (μ/L)) f g L z x₀ (count (μ/L)) ≤ rate (μ/L)*(f x₀-z) := by
  rcases (B.obj.lower x₀).eq_or_lt with hx|hx
  · simp [uniformLoss,gridLoss,gap,result,hx.symm,avg,Plan.mean]
  let l := √((f x₀-z)/L)
  have ht := div_pos (sub_pos.mpr hx) B.pos
  have hh : 0 < l := Real.sqrt_pos.mpr ht
  have hs : l^2=(f x₀-z)/L := Real.sq_sqrt ht.le
  have hi := B.lift_loss hh hs hx (sample (μ/L)) (count (μ/L))
  rw [hi.1,hi.2,mul_comm (rate _)]
  have hu := at_parameter hp hl _ (B.valid hh) (B.normalized hh hs)
  exact ⟨mul_le_mul_of_nonneg_left hu.1 (sub_nonneg.mpr hx.le),
    mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hx.le)⟩
end Given

end PL01.Family.Coin.Seeds.Interval.Uniform
