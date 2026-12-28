import Family.ADual
/-! One-coordinate perturbations and complementarity on a mesh. -/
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


def move (ν : κ → ℝ) (j : κ) (r : ℝ) (i : κ) := ν i + if i=j then r else 0

lemma load_move (j : κ) (r t : ℝ) : loadAt G τ (move ν j r) t =
    loadAt G τ ν t + if τ j ≤ t then r • G j else 0 := by
  let K (i : κ) := if i=j then (if τ j ≤ t then r • G j else 0) else 0
  rw [show (if τ j ≤ t then r • G j else 0)=∑ i,K i by simp [K]]
  rw [loadAt,loadAt,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i=j
  · subst i
    by_cases he : τ j ≤ t <;> simp [K,move,he,add_smul]
  simp [K,move,h]

lemma linear_move (j : κ) (r : ℝ) :
    ∑ i,move ν j r i * C i = ∑ i,ν i * C i + r*C j := by
  simp [move,add_mul,Finset.sum_add_distrib,ite_mul]

def fieldV (w : ℝ → ℝ) (G : κ → E) (τ ν : κ → ℝ) (t : ℝ) :=
  w t • unit (loadAt G τ ν t)

lemma cost_move (h : Mesh S b w) (h0 : 0 ∈ S) (j : κ) (r : ℝ) :
    cost S w G τ C (move ν j r) ≤ cost S w G τ C ν +
      r*(C j+⟪G j,tail S (fieldV w G τ ν) (τ j)⟫)+r^2*(b*‖G j‖^2/2) := by
  let W := fieldV w G τ ν
  let U := loadAt G τ ν
  have aux (t : ℝ) (ht : t ∈ S) :
      w t*scale (loadAt G τ (move ν j r) t) ≤
        w t*scale (U t)+r*⟪G j,(if τ j ≤ t then W t else 0)⟫+
        w t*(r^2*‖G j‖^2/2) := by
    rw [load_move]
    by_cases he : τ j ≤ t
    · rw [ite_eq_left he,ite_eq_left he,show W t=w t • unit (U t) from rfl,
        real_inner_smul_right]
      have e := mul_le_mul_of_nonneg_left (scale_upper (U t) (r • G j)) (h.nn _ ht)
      rw [real_inner_smul_right,real_inner_comm (G j) (unit (U t)),norm_smul,
        Real.norm_eq_abs,mul_pow,sq_abs] at e
      change w t*scale (U t + r • G j) ≤ _
      linarith only [e]
    rw [ite_eq_right he,ite_eq_right he,add_zero,inner_zero_right,mul_zero,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (h.nn _ ht) (by positivity))
  have he := Finset.sum_le_sum aux
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,h.total h0] at he
  rw [cost,linear_move,cost,tail,inner_sum]
  unfold W U at he
  linarith only [he]




lemma Best.nonneg (h : Best S w G τ C ν) (j : κ) (hr : 0 ≤ ν j+r) :
    0 ≤ move ν j r := by
  intro i
  change (0:ℝ) ≤ _
  by_cases hi : i=j
  · subst i;simpa [move] using hr
  simpa [move,hi] using (show (0:ℝ) ≤ ν i from h.nn i)

lemma perturb_test {c d a : ℝ} (hn : 0 ≤ a)
    (h : ∀ r, 0 ≤ a+r → 0 ≤ r*c+r^2*d) :
    0 ≤ c ∧ (0 < a → c=0) := by
  have co : Continuous (fun r => c+r*d) := by fun_prop
  have h1 : 0 ≤ c := by
    have ht : Tendsto (fun r => c+r*d) (𝓝[>] 0) (𝓝 c) := by
      simpa using (co.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact nonneg_of_mul_nonneg_right
      (show 0 ≤ r*(c+r*d) by linarith only [h _ (add_nonneg hn (le_of_lt hr))]) hr
  refine ⟨h1,fun hp => le_antisymm ?_ h1⟩
  have ht : Tendsto (fun r => c+r*d) (𝓝[<] 0) (𝓝 c) := by
    simpa using (co.continuousWithinAt (x:=0) (s:=Iio 0)).tendsto
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (neg_neg_of_pos hp)] with r hr
  apply le_of_mul_le_mul_left _ (neg_pos.mpr hr.2)
  linarith only [h r (by linarith only [hr.1])]

lemma Best.kkt (h : Best S w G τ C ν) (m : Mesh S b w) (h0 : 0 ∈ S) (j : κ) :
    0 ≤ C j + ⟪G j,tail S (fieldV w G τ ν) (τ j)⟫ ∧
      (0 < ν j → C j + ⟪G j,tail S (fieldV w G τ ν) (τ j)⟫=0) := by
  refine perturb_test (d:=b*‖G j‖^2/2) (h.nn j) ?_
  intro r hr
  linarith only [(h.least _ (h.nonneg j hr)).trans (cost_move m h0 j r)]
