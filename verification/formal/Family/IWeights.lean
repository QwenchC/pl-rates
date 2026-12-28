import Family.IPotential
/-! A linear sequence of potential coefficients with half weights on both ends. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

namespace Ill
open Module Submodule
variable {ε κ H s t z : ℝ} {Y e x v : E} {S : Set (E × ℝ)} {u : E × ℝ}
variable {ρ d c : ℝ} {i n : ℕ}

def decay (ρ : ℝ) (i : ℕ) := 1-3*ρ*i
def edge (d : ℝ) := (√2/2)/√d
def core (d : ℝ) := 1/√d
def head (ρ : ℝ) (i : ℕ) := if i=0 then edge (decay ρ i) else core (decay ρ i)
def coeff (ρ : ℝ) (n i : ℕ) := if i=n+1 then edge (decay ρ i) else head ρ i

lemma small_root : (2:ℝ)/3 ≤ √2/2 := by
  nlinarith only [Real.sqrt_nonneg 2,Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]

lemma edge_data (hd : 0 < d) (hu : d ≤ 1) :
    √2/2 ≤ edge d ∧ 0 < edge d ∧ d*edge d^2=1/2 := by
  have hm : √d ≤ 1 := Real.sqrt_le_one.mpr hu
  unfold edge
  refine ⟨(le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right (by positivity) hm),
    by positivity,?_⟩
  rw [div_pow,div_pow,Real.sq_sqrt hd.le,Real.sq_sqrt (by norm_num)]
  field_simp

lemma core_data (hd : 0 < d) (hu : d ≤ 1) :
    1 ≤ core d ∧ 0 < core d ∧ d*core d^2=1 := by
  have hm : √d ≤ 1 := Real.sqrt_le_one.mpr hu
  unfold core
  refine ⟨(le_div_iff₀ (by positivity)).mpr (by simpa),by positivity,?_⟩
  rw [div_pow,Real.sq_sqrt hd.le]
  field_simp

lemma left_charge (hc : 0 < c) (he : 2/3 ≤ c ∧ d*c^2=1/2 ∨ 1 ≤ c ∧ d*c^2=1) :
    d*c+1/(2*c) ≤ 3/2 := by
  field_simp
  rcases he with ⟨h,m⟩|⟨h,m⟩ <;> linarith only [h,m]

lemma right_charge (hd : 0 < d) (hu : d ≤ 1) :
    2*d*core d-1/(2*core d) ≤ 3/2 ∧ 2*d*edge d ≤ 3/2 := by
  obtain ⟨hi,hc,m⟩ := core_data hd hu
  obtain ⟨he,hp,s⟩ := edge_data hd hu
  constructor
  · field_simp
    linarith only [hi,m]
  · apply le_of_mul_le_mul_right _ hp
    linarith only [he,s,small_root]

lemma decay_le (h : 0 < ρ) (i : ℕ) : decay ρ i ≤ 1 :=
  sub_le_self _ (by positivity)

lemma decay_diff (ρ : ℝ) (i : ℕ) : decay ρ i-decay ρ (i+1)=3*ρ := by
  unfold decay
  push_cast
  ring

lemma decay_mono (h : 0 < ρ) (hi : i ≤ n) : decay ρ n ≤ decay ρ i := by
  unfold decay
  gcongr

lemma head_data (h : 0 < ρ) (hd : 0 < decay ρ i) :
    0 < head ρ i ∧ decay ρ i*head ρ i+1/(2*head ρ i) ≤ 3/2 := by
  have hu := decay_le h i
  unfold head
  split
  · obtain ⟨he,hp,m⟩ := edge_data hd hu
    exact ⟨hp,left_charge hp (.inl ⟨small_root.trans he,m⟩)⟩
  · obtain ⟨hi,hp,m⟩ := core_data hd hu
    exact ⟨hp,left_charge hp (.inr ⟨hi,m⟩)⟩

def total (ρ : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => total ρ i+head ρ i

lemma total_bound (h : 0 < ρ) (hd : 0 < decay ρ n) : √2/2+n ≤ total ρ (n+1) := by
  induction n with
  | zero =>
    rw [total,total,head,ite_eq_left rfl]
    simpa using (edge_data hd (decay_le h 0)).1
  | succ n ih =>
    have hl := ih (hd.trans_le (decay_mono h (Nat.le_succ n)))
    have he : 1 ≤ head ρ (n+1) := by
      rw [head,ite_eq_right (Nat.succ_ne_zero _)]
      exact (core_data hd (decay_le h _)).1
    rw [total]
    push_cast
    linarith only [hl,he]

lemma total_nn (h : 0 < ρ) (hd : 0 < decay ρ n) : 0 ≤ total ρ n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    exact (show 0 ≤ √2/2+n by positivity).trans
      (total_bound h (hd.trans_le (decay_mono h (Nat.le_succ n))))

lemma cost_bound (h : 0 < ρ) (hd : 0 < decay ρ (n+1)) :
    mass n ≤ total ρ (n+1)+edge (decay ρ (n+1)) := by
  unfold mass
  linarith only [total_bound h (hd.trans_le (decay_mono h (Nat.le_succ n))),
    (edge_data hd (decay_le h _)).1]
