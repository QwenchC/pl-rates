import Papers.SeedMove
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

namespace Plan
def width (q : Plan) := q.a-q.d
def extra₀ (q : Plan) := (q.L*q.ω+(1-q.L)*q.β+q.L*(q.M-q.β))*q.width^2/4
def extra₁ (q : Plan) := q.L*q.ω*q.width
end Plan

namespace Run
variable (r : Run q F A B P H U V X)
include r

lemma travel (g : Good q) :
    ‖H‖ ≤ q.width*‖A‖ ∧ ‖q.siteR A-q.siteT A‖=q.width*‖A‖ := by
  have hh := ng_lip F (q.siteR A) (q.siteT A)
  rw [r.r,r.t,add_sub_add_left_eq_sub,add_sub_cancel_left] at hh
  have he : ‖q.siteR A-q.siteT A‖=q.width*‖A‖ := by
    rw [Plan.siteR,Plan.siteT,←sub_smul,add_sub_add_left_eq_sub,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr g.d.2)]
    rfl
  exact ⟨hh.trans_eq he,he⟩

lemma test_bound (g : Good q) (m : Model q.D F) :
    tests q F A B P H ≤
    q.dues A B (q.mix U V X) P H (probeFee q F A) (finalFees q F A B P H) (extra q F A)+
      q.extra₀*‖A‖^2+q.extra₁*‖A‖*‖P‖ := by
  have ha := mul_le_mul_of_nonneg_left (gap_at_probe m g r.t r.b) (mul_nonneg g.L.1 g.om)
  have hb := mul_le_mul_of_nonneg_left (move m g (q.siteT A) (q.siteR A)).1
    (mul_nonneg (sub_nonneg.mpr g.L.2) g.βp)
  have hc := mul_le_mul_of_nonneg_left (move m g (q.siteR A) (q.siteT A)).1
    (mul_nonneg g.L.1 (sub_nonneg.mpr g.M))
  rw [norm_sub_rev] at hb
  rw [(r.travel g).2] at ha hb hc
  rw [r.bill_mix g,Plan.extra₀,Plan.extra₁]
  linarith only [ha,hb,hc]
end Run

end Coin.Seeds
end PL01.Family
