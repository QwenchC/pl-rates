import Papers.PathDerivative
/-! Paper III. Matrix moments of the cumulative weights and the nonnegative speed remainder. -/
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

structure Gauge (ι : Type*) (a : ℝ) where
  law : ι → Weight
  ω : ℝ → ℝ
  omega_int : Integrable ω timeMeasure
  omega_pos : ∀ᵐ t ∂timeMeasure, 0 ≤ ω t ∧ (ω t = 0 → ∀ i,(law i).density t=0)
  entries : ∀ i j, Integrable (fun t => (law i).density t*(law j).density t/(2*a*ω t)) timeMeasure

namespace Gauge
variable (P : Gauge ι a) (d : ι → Site E)

def U (i : ι) := (P.law i).total
def W (i : ι) (t : ℝ) := (P.law i).density t
def before (i : ι) := ∫ u, u^2 ∂(P.law i).μ
def K := (∑ i, (P.U i-P.before i)) - ∫ t, P.ω t ∂timeMeasure
def M (i j : ι) (t : ℝ) := P.W i t * P.W j t / (2*a*P.ω t)
def L (i j : ι) := ∫ t, P.M i j t ∂timeMeasure
def gram := ∑ i, ∑ j, P.L i j * ⟪(d i).g,(d j).g⟫
def drift (t : ℝ) := combine d (fun j => P.W j t)
def quadratic (t : ℝ) := ‖P.drift d t‖^2 / (2*a*P.ω t)
def power (X : ℝ → E) (t : ℝ) := ∑ j, P.W j t * deriv (plane (d j) X) t
def rest (A : ℝ) (X : ℝ → E) (t : ℝ) := P.ω t*A + P.quadratic d t - P.power d X t

omit [Fintype ι] in
lemma symm (i j : ι) : P.L i j = P.L j i := by
  unfold L M
  simp only [mul_comm (P.W i _)]

omit [CompleteSpace E] in
lemma expand (t : ℝ) : P.quadratic d t = ∑ i, ∑ j, P.M i j t * ⟪(d i).g,(d j).g⟫ := by
  rw [quadratic,← real_inner_self_eq_norm_sq,drift,combine,sum_inner,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left,real_inner_smul_right,M];ring

omit [CompleteSpace E] in
lemma quadratic_int : Integrable (P.quadratic d) timeMeasure := by
  simp_rw [show P.quadratic d = fun t => ∑ i, ∑ j, P.M i j t * ⟪(d i).g,(d j).g⟫ from
    funext (P.expand d)]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (P.entries i j).mul_const _))

omit [CompleteSpace E] in
lemma integral_quadratic : (∫ t, P.quadratic d t ∂timeMeasure) = P.gram d := by
  have hi (i j) : Integrable (fun t => P.M i j t * ⟪(d i).g,(d j).g⟫) timeMeasure :=
    (P.entries i j).mul_const _
  simp_rw [P.expand d]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _

omit [CompleteSpace E] in
lemma power_int (H : Speed R X) : Integrable (P.power d X) timeMeasure :=
  integrable_finsetSum _ (fun i _ => ((P.law i).parts (H.ac (d i))).2.1)

omit [CompleteSpace E] in
lemma rest_int (H : Speed R X) (A : ℝ) : Integrable (P.rest d A X) timeMeasure :=
  ((P.omega_int.mul_const A).add (P.quadratic_int d)).sub (P.power_int d H)

omit [CompleteSpace E] in
lemma rest_pos (H : Speed R X) (ha : 0<a) (hr : a*R^2/2=A) :
    ∀ᵐ t ∂timeMeasure, 0 ≤ P.rest d A X t := by
  filter_upwards [P.omega_pos,H.linear d P.W] with t ht hd
  rw [rest,sub_nonneg]
  rcases ht.1.eq_or_lt with e|e
  · have hz : ∀ j, P.W j t = 0 := ht.2 e.symm
    simp [power,hz,quadratic,← e]
  exact young ha e hr hd

end Gauge
end TwoQuery.Dual
end PL01.Family
