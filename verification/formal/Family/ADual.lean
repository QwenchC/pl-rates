import Family.AVelocity
/-! An elementary finite dual problem and an absolute mass bound. -/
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

def loadAt (G : κ → E) (τ ν : κ → ℝ) (t : ℝ) : E :=
  ∑ j, if τ j ≤ t then ν j • G j else 0

def cost (S : Finset ℝ) (w : ℝ → ℝ) (G : κ → E) (τ C ν : κ → ℝ) : ℝ :=
  ∑ j, ν j * C j + ∑ t ∈ S, w t * scale (loadAt G τ ν t)

lemma duality (S : Finset ℝ) (V : ℝ → E) (G : κ → E) (τ ν : κ → ℝ) :
    ∑ j,ν j * ⟪G j,tail S V (τ j)⟫ =
      ∑ t ∈ S,⟪loadAt G τ ν t,V t⟫ := by
  simp only [tail,inner_sum,Finset.mul_sum,loadAt,sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
  split <;> simp [real_inner_smul_left]

lemma Mesh.total (h : Mesh S b w) (h0 : 0 ∈ S) : ∑ s ∈ S,w s = b := by
  calc
    _ = tail S w 0 := Finset.sum_congr rfl fun t ht =>
      (ite_eq_left (h.inside _ ht).1).symm
    _ = b := by rw [h.width _ h0,sub_zero]

lemma cost_zero (h : Mesh S b w) (h0 : 0 ∈ S) :
    cost S w G τ C 0=b := by simp [cost,scale,loadAt,h.total h0]

lemma cost_bound {V : ℝ → E} {ε : ℝ} (_h : Mesh S b w)
    (hv : ∀ t ∈ S, ‖V t‖ ≤ w t)
    (hc : ∀ j, ε ≤ C j+⟪G j,tail S V (τ j)⟫)
    (hn : 0 ≤ ν) : ε * ∑ j,ν j ≤ cost S w G τ C ν := by
  have he : ε * ∑ j,ν j ≤ ∑ j,ν j * (C j+⟪G j,tail S V (τ j)⟫) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_comm];exact mul_le_mul_of_nonneg_left (hc j) (hn j)
  simp only [mul_add,Finset.sum_add_distrib,duality] at he
  apply he.trans
  apply add_le_add_right
  refine Finset.sum_le_sum fun s hs => ?_
  rw [mul_comm]
  have hq : ‖loadAt G τ ν s‖ ≤ scale (loadAt G τ ν s) := by
    nlinarith only [scale_sq (loadAt G τ ν s),scale_pos (loadAt G τ ν s)]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul hq (hv s hs) (norm_nonneg _) (scale_pos _).le)

lemma cost_cont (S : Finset ℝ) (w : ℝ → ℝ) (G : κ → E) (τ C : κ → ℝ) :
    Continuous (cost S w G τ C) := by
  unfold cost scale loadAt
  simp only [←Finset.sum_filter]
  fun_prop



structure Best (S : Finset ℝ) (w : ℝ → ℝ) (G : κ → E) (τ C ν : κ → ℝ) : Prop where
  nn : 0 ≤ ν
  least : ∀ η, 0 ≤ η → cost S w G τ C ν ≤ cost S w G τ C η

lemma minimize {V : ℝ → E} {ε : ℝ} (h : Mesh S b w) (h0 : 0 ∈ S)
    (hv : ∀ t ∈ S, ‖V t‖ ≤ w t) (he : 0 < ε)
    (hc : ∀ j, ε ≤ C j+⟪G j,tail S V (τ j)⟫) :
    ∃ ν, Best S w G τ C ν ∧ ∑ j,ν j ≤ b/ε := by
  let R : κ → ℝ := fun _ => b/ε
  have ha : 0 ≤ R := fun _ => div_nonneg (h.inside _ h0).2 he.le
  obtain ⟨ν,hν,hb⟩ := (isCompact_Icc (a:=0) (b:=R)).exists_isMinOn
    ⟨0,le_rfl,ha⟩ (cost_cont S w G τ C).continuousOn
  have hν' : cost S w G τ C ν ≤ b := by
    exact (show cost S w G τ C ν ≤ cost S w G τ C 0 from hb (show (0:κ → ℝ) ∈ Icc 0 R from ⟨le_rfl,ha⟩)).trans_eq (cost_zero h h0)
  have ht (η : κ → ℝ) (hη : 0 ≤ η) (ht : cost S w G τ C η ≤ b) :
      ∑ j,η j ≤ b/ε := by
    rw [le_div_iff₀ he,mul_comm]
    exact (cost_bound h hv hc hη).trans ht
  refine ⟨ν,⟨hν.1,?_⟩,ht ν hν.1 hν'⟩
  intro η hη
  rcases le_total b (cost S w G τ C η) with h'|h'
  · exact hν'.trans h'
  apply hb
  exact ⟨hη,fun j => (Finset.single_le_sum (f:=η) (fun i _ => hη i)
    (Finset.mem_univ j)).trans (ht _ hη h')⟩
