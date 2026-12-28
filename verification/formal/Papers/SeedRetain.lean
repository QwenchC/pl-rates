import Papers.SeedBudget
import Papers.SeedBalance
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

structure Core where
  aa : ℝ
  ap : ℝ
  bp : ℝ
  ah : ℝ

def two (q : Plan) : Core := ⟨(1-q.a)/2*(q.t*q.a)^2,-(1-q.a)*(q.t*q.a),
  (1-q.a)*(q.t*q.a),0⟩
def three (q : Plan) : Core := ⟨0,-2*(1-q.a)*q.width,0,-2*(1-q.a)*q.width⟩
def Core.keep (c : Core) (q : Plan) (A B P H : E) (e : ℝ) :=
    c.aa*‖A-B‖^2+(1-q.a)/2*‖P‖^2+q.γ*e+c.ap*⟪A,P⟫+c.bp*⟪B,P⟫+c.ah*⟪A,H⟫
def target (q : Plan) (A P : E) :=
  (1-q.a)/2*(max (‖P‖-1.708*q.t*‖A‖) 0)^2

lemma Good.lo (g : Good q) : 0 ≤ 1-q.a := by linarith only [g.a.2]
lemma Good.width (g : Good q) : 0 ≤ q.width := sub_nonneg.mpr g.d.2

omit [CompleteSpace E] in
lemma pair (g : Good q) (h : ‖B‖ ≤ 1.415*‖A‖) {e : ℝ}
    (hg : 0 ≤ q.γ) (he : 0 ≤ e) (P H : E) :
    target q A P ≤ (two q).keep q A B P H e := by
  have hi : ‖(q.t*q.a) • (A-B)‖ ≤ 1.708*q.t*‖A‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg g.t.1.le g.ap)]
    have hb : ‖A-B‖ ≤ 2.415*‖A‖ := by linarith only [h,norm_sub_le A B]
    have hh := mul_le_mul_of_nonneg_left hb (mul_nonneg g.t.1.le g.ap)
    linarith only [hh,mul_le_mul_of_nonneg_right g.a.2 (mul_nonneg g.t.1.le (norm_nonneg A)),
      mul_nonneg g.t.1.le (norm_nonneg A)]
  have hu : max (‖P‖-1.708*q.t*‖A‖) 0 ≤ ‖P-(q.t*q.a) • (A-B)‖ :=
    max_le (by linarith only [hi,norm_sub_norm_le P ((q.t*q.a) • (A-B))]) (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) hu 2)
    (div_nonneg g.lo (by norm_num : (0:ℝ) ≤ 2))).trans
  rw [norm_sub_sq_real,real_inner_smul_right,inner_sub_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,real_inner_comm A P,real_inner_comm B P]
  simp only [Core.keep,two]
  linarith only [mul_nonneg hg he]

namespace Run
variable (r : Run q F A B P H U V X)
include r

lemma midpoint (g : Good q) (m : Model q.D F) :
    q.width*⟪A,P+H⟫+⟪P+H,H⟫ ≤ extra q F A := by
  have h := add_nonneg (m.fees g.hp (q.siteR A) (q.siteB A))
    (m.fees g.hp (q.siteT A) (q.siteR A))
  simp only [extra,fee,r.b,r.t,r.r] at h ⊢
  simp only [Plan.siteT,Plan.siteR,Plan.width,inner_add_left,inner_add_right,
    inner_sub_right,real_inner_smul_right,real_inner_comm A P,real_inner_comm A H] at h ⊢
  linarith only [h]
end Run

end Coin.Seeds
end PL01.Family
