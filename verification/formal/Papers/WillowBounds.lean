import Papers.WillowDeriv
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

namespace Patch
def squeeze (D : Patch A) (e : Expr) (m n q : ℤ) :=
  let X := D.obs e
  X.ok && decide (0<q ∧
    m*D.width<q*(A.atInt X 1-3*A.rest X) ∧ q*(A.atInt X 1+3*A.rest X)< n*D.width)

def bend (D : Patch A) (e : Expr) (m n q : ℤ) :=
  let X := D.obs e
  X.ok && decide (2≤A.d ∧ 0<q ∧
    m*D.width^2<q*A.unit*(2*A.atInt X 2-25*A.rest₂ X) ∧
    q*A.unit*(2*A.atInt X 2+25*A.rest₂ X)< n*D.width^2)

namespace Tested
variable {f : ℝ → ℝ} {m n q : ℤ} (H : D.Tested F)
  (ha : AnalyticAt ℝ f x) (he : f ∘ D.time =ᶠ[𝓝 (D.coord x)] D.val F e)
  (hc : D.core x)
include H ha he hc
lemma velocity (h : D.squeeze e m n q=true) :
    deriv f x∈Ioo ((m:ℝ)/q) ((n:ℝ)/q) := by
  simp only [squeeze,Bool.and_eq_true,decide_eq_true_eq] at h
  have hl : (m:ℝ)*D.width<q*((A.atInt (D.obs e) 1:ℝ)-3*A.rest (D.obs e)) := by exact_mod_cast h.2.2.1
  have hh : (q:ℝ)*((A.atInt (D.obs e) 1:ℝ)+3*A.rest (D.obs e))< n*D.width := by exact_mod_cast h.2.2.2
  have hp : 0<(q:ℝ) := by exact_mod_cast h.2.1
  have hi : 0<(D.width:ℝ) := by exact_mod_cast H.positive.2
  have hs := H.slope h.1 hc
  rw [H.first_rate ha he,Patch.span,Grid.real,
    show (A.unit:ℝ)*(deriv f x*(D.width/A.unit))=deriv f x*D.width by have := A.up_real;field_simp] at hs
  have he' := abs_le.mp hs
  rw [mem_Ioo,div_lt_iff₀ hp,lt_div_iff₀ hp]
  constructor <;> apply lt_of_mul_lt_mul_right _ hi.le
  · linarith only [hl,mul_le_mul_of_nonneg_left he'.1 hp.le]
  linarith only [hh,mul_le_mul_of_nonneg_left he'.2 hp.le]

lemma curvature (h : D.bend e m n q=true) :
    deriv (deriv f) x∈Ioo ((m:ℝ)/q) ((n:ℝ)/q) := by
  simp only [bend,Bool.and_eq_true,decide_eq_true_eq] at h
  have hl : (m:ℝ)*(D.width:ℝ)^2<q*A.unit*(2*(A.atInt (D.obs e) 2:ℝ)-25*A.rest₂ (D.obs e)) :=
    by exact_mod_cast h.2.2.2.1
  have hh : (q:ℝ)*A.unit*(2*(A.atInt (D.obs e) 2:ℝ)+25*A.rest₂ (D.obs e))< n*(D.width:ℝ)^2 :=
    by exact_mod_cast h.2.2.2.2
  have hp : 0<(q:ℝ) := by exact_mod_cast h.2.2.1
  have hi : 0<(D.width:ℝ)^2 := sq_pos_of_pos (by exact_mod_cast H.positive.2)
  have hu := A.up_real
  have hs := H.second h.1 h.2.1 hc
  have heq : (A.unit:ℝ)*(deriv (deriv f) x*D.span*D.span)=
      deriv (deriv f) x*(D.width:ℝ)^2/A.unit := by rw [Patch.span,Grid.real];field_simp
  rw [H.second_rate ha he,heq] at hs
  have he' := abs_le.mp hs
  rw [mem_Ioo,div_lt_iff₀ hp,lt_div_iff₀ hp]
  constructor <;> apply lt_of_mul_lt_mul_right _ hi.le
  · have hy := (le_div_iff₀ hu).mp (show 2*(A.atInt (D.obs e) 2:ℝ)-25*A.rest₂ (D.obs e)≤
        deriv (deriv f) x*(D.width:ℝ)^2/A.unit by linarith only [he'.1])
    linarith only [hl,mul_le_mul_of_nonneg_left hy hp.le]
  have hy := (div_le_iff₀ hu).mp (show deriv (deriv f) x*(D.width:ℝ)^2/A.unit≤
    2*(A.atInt (D.obs e) 2:ℝ)+25*A.rest₂ (D.obs e) by linarith only [he'.2])
  linarith only [hh,mul_le_mul_of_nonneg_left hy hp.le]
end Tested
end Patch

end PL01.Family.TwoQuery.Slate
