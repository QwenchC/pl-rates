import Papers.DualCost
/-! Paper III §4. Exact decomposition into a signed wall term and a nonnegative speed term. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace TwoQuery.Dual
open Interp MeasureTheory
variable {a b t : ℝ}
variable {ι : Type*} [Fintype ι] {R A : ℝ} {X : ℝ → E}
namespace Gauge
variable (P : Gauge ι a) (d : ι → Site E)


def slack (A : ℝ) (X : ℝ → E) (j : ι) (t : ℝ) := t^2*A-plane (d j) X t

def walls (A : ℝ) (X : ℝ → E) := ∑ j, ∫ t, slack d A X j t ∂(P.law j).μ

def bill (A : ℝ) (Y : E) :=
  (∑ j, P.U j * ((d j).test 0 Y - A)) + P.K*A - P.gram d

omit [Fintype ι] in
lemma second (j : ι) : Integrable (fun t => t^2) (P.law j).μ := by
  apply (integrable_const (1:ℝ)).mono' (by fun_prop)
  filter_upwards [(P.law j).range] with u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ hu.1 hu.2

omit [CompleteSpace E] [Fintype ι] in
lemma scalar (H : Speed R X) (A : ℝ) (j : ι) :
    (∫ t, P.W j t * deriv (plane (d j) X) t ∂timeMeasure) =
      P.U j * (d j).test 0 (X 1) - P.before j*A +
      ∫ t, slack d A X j t ∂(P.law j).μ := by
  obtain ⟨hf,_,hp⟩ := (P.law j).parts (H.ac (d j))
  unfold W U before slack
  rw [integral_sub ((P.second j).mul_const A) hf,integral_mul_const,hp]
  unfold plane
  ring

omit [CompleteSpace E] in
lemma statement (H : Speed R X) (A : ℝ) :
    P.bill d A (X 1) = -P.walls d A X - ∫ t, P.rest d A X t ∂timeMeasure := by
  have hi (j) : Integrable (fun t => P.W j t * deriv (plane (d j) X) t) timeMeasure :=
    ((P.law j).parts (H.ac (d j))).2.1
  have h1 : Integrable (fun t => P.ω t*A + P.quadratic d t) timeMeasure :=
    (P.omega_int.mul_const A).add (P.quadratic_int d)
  unfold bill K walls rest
  rw [integral_sub h1 (P.power_int d H),integral_add (P.omega_int.mul_const A) (P.quadratic_int d),
    integral_mul_const,integral_quadratic]
  unfold power
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  simp_rw [P.scalar d H A,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

omit [CompleteSpace E] in
lemma price (H : Speed R X) (ha : 0<a) (hr : a*R^2/2=A) :
    P.bill d A (X 1) ≤ -P.walls d A X := by
  rw [P.statement d H A]
  exact sub_le_self _ (integral_nonneg_of_ae (P.rest_pos d H ha hr))

omit [CompleteSpace E] in
lemma margin (μ : ι → ℝ) (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ j, μ j ≤ slack d A X j t)
    (H : Speed R X) : (∑ j, P.U j * μ j) ≤ P.walls d A X := by
  refine Finset.sum_le_sum fun j _ => ?_
  have hi : Integrable (slack d A X j) (P.law j).μ :=
    ((P.second j).mul_const A).sub ((P.law j).parts (H.ac (d j))).1
  have hs := integral_mono_ae (integrable_const (μ j)) hi
    ((P.law j).range.mono (fun u hu => h u hu j))
  rw [integral_const,smul_eq_mul] at hs
  exact hs

omit [CompleteSpace E] in
lemma path (H : Speed R X) (ha : 0<a) (hr : a*R^2/2=A)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ j, (d j).test 0 (X t) ≤ t^2*A) :
    P.bill d A (X 1) ≤ 0 := by
  refine (P.price d H ha hr).trans (neg_nonpos.mpr ?_)
  refine Finset.sum_nonneg fun j _ => integral_nonneg_of_ae ?_
  filter_upwards [(P.law j).range] with t ht
  exact sub_nonneg.mpr (h _ ht j)

end Gauge
end TwoQuery.Dual
end PL01.Family
