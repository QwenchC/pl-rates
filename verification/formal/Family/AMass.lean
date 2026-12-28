import Family.AMesh
/-! Cumulative nonnegative multipliers indexed by wall and time. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp
namespace Arcs
open Module Submodule
variable {ι : Type*} [Fintype ι] {g : ι → E} {I J : Finset ι}
variable {a b c d r s t z : ℝ} {x y q : E} {U : ℝ → E} {Z : ℝ → ℝ}

omit [CompleteSpace E]
open scoped Classical
variable {S : Finset ℝ} {w : ℝ → ℝ}
variable {κ : Type*} [Fintype κ] {G : κ → E} {C τ ν : κ → ℝ}


abbrev Index (ι : Type*) (S : Finset ℝ) := ι × ↥S

def walls (S : Finset ℝ) (g : ι → E) (j : Index ι S) := g j.1
abbrev dates (j : Index ι S) := j.2.val
def mass (x : Index ι S → ℝ) (t : ℝ) (i : ι) :=
  ∑ r : ↥S,if r.val ≤ t then x (i,r) else 0

variable {x' : Index ι S → ℝ}

lemma score (x : Index ι S → ℝ) (g : ι → E) (t : ℝ) :
    loadAt (walls S g) dates x t = center g (mass x t) := by
  rw [loadAt,Fintype.sum_prod_type,center]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mass,Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [dates,walls]
  split <;> simp

omit [Fintype ι] in
lemma mass_up (hx : 0 ≤ x') : Monotone (mass x') := by
  intro s t hst i
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases h : r.val ≤ s
  · simp only [ite_eq_left h,ite_eq_left (h.trans hst),le_refl]
  rw [ite_eq_right h]
  exact ite_nonneg (hx _) le_rfl

lemma mass_cost (hx : 0 ≤ x') (t : ℝ) (i : ι) :
    mass x' t i ≤ ∑ j,x' j := by
  rw [Fintype.sum_prod_type]
  apply le_trans _ (Finset.single_le_sum
    (f:=fun j => ∑ r : ↥S, x' (j,r)) (fun _ _ => Finset.sum_nonneg fun _ _ => hx _)
    (Finset.mem_univ i))
  refine Finset.sum_le_sum fun r _ => ?_
  split
  · exact le_rfl
  exact hx _

omit [Fintype ι] in
lemma mass_jump (hx : 0 ≤ x') (i : ι) (h : mass x' s i < mass x' t i) :
    ∃ r : ↥S, s < r.val ∧ r.val ≤ t ∧ 0 < x' (i,r) := by
  obtain ⟨r,_,hr⟩ := Finset.exists_lt_of_sum_lt h
  by_cases ht : r.val ≤ t
  · rw [ite_eq_left ht] at hr
    exact ⟨r,lt_of_not_ge (by intro e;rw [ite_eq_left e] at hr;exact lt_irrefl _ hr),
      ht,by split at hr <;> first | exact hr | exact (lt_irrefl _ hr).elim⟩
  rw [ite_eq_right ht] at hr
  split at hr
  · exact False.elim (not_lt.mpr (hx _) hr)
  exact False.elim (lt_irrefl _ hr)

lemma wall_near {D : ℝ → E} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t)
    (hl : ‖D s-D r‖ ≤ r-s) (he : r^2/2+⟪q,D r⟫=z) :
    s^2/2+⟪q,D s⟫ ≤ z + ‖q‖*(t-s) := by
  have e := (real_inner_le_norm q _).trans
    (mul_le_mul_of_nonneg_left (hl.trans (show r-s ≤ t-s by linarith only [hrt])) (norm_nonneg _))
  rw [inner_sub_right] at e
  linarith only [he,e,pow_le_pow_left₀ hs hsr 2]
