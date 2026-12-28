import Papers.FixedConvex
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

variable {ι : Type} [Fintype ι] {S : Set (ι → ℝ)} {g : StrongDual ℝ (ι → ℝ)}

def cone (ι : Type) (r : ℝ) : Set (ι → ℝ) := {x | ∀ i,r < x i}
lemma cone_open (ι : Type) [Fintype ι] (r : ℝ) : IsOpen (cone ι r) := by
  have he : cone ι r=⋂ i : ι,{x : ι → ℝ | r < x i} := by ext;simp [cone]
  rw [he]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))

lemma cone_convex (ι : Type) (r : ℝ) : Convex ℝ (cone ι r) := by
  intro x hx y hy a b ha hb he i
  exact convex_Ioi (𝕜:=ℝ) r (hx i) (hy i) ha hb he

lemma hyperplane (h : Convex ℝ S) (hm : ∀ x ∈ S,∃ i, x i ≤ r) :
    ∃ (g : StrongDual ℝ (ι → ℝ)) (a : ℝ),
      (∀ x ∈ cone ι r,a<g x) ∧ ∀ x ∈ S,g x ≤ a := by
  obtain ⟨f,v,hf,hv⟩ := geometric_hahn_banach_open (cone_convex ι r) (cone_open ι r) h
    (Set.disjoint_left.mpr (by
      intro x hx hs
      obtain ⟨i,hi⟩ := hm x hs
      exact (hx i).not_ge hi))
  exact ⟨-f,-v,fun x hx => neg_lt_neg (hf x hx),fun x hx => neg_le_neg (hv x hx)⟩

omit [Fintype ι]
lemma nonnegative (h : ∀ x ∈ cone ι r,a<g x) (w : ι → ℝ) (hw : ∀ i,0 ≤ w i) : 0 ≤ g w := by
  let v := fun _ : ι => r+1
  have hv : v ∈ cone ι r := fun _ => lt_add_one _
  by_contra! he
  let t := (a-g v)/g w
  have ht : 0 ≤ t := div_nonneg_of_nonpos (sub_nonpos.mpr (h v hv).le) he.le
  have hh := h (v+t • w) (fun i => (hv i).trans_le
    (le_add_of_nonneg_right (mul_nonneg ht (hw i))))
  rw [map_add,map_smul,smul_eq_mul] at hh
  unfold t at hh
  rw [div_mul_cancel₀ _ he.ne] at hh
  linarith only [hh]

lemma on_edge (h : ∀ x ∈ cone ι r,a<g x) : a ≤ g (fun _ => r) := by
  have ht : Tendsto (fun t : ℝ => g (fun _ => r+t)) (𝓝[>] (0:ℝ)) (𝓝 (g (fun _ => r))) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun t : ℝ => g (fun _ => r+t)) by fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t hp
  exact (h _ (fun _ => lt_add_of_pos_right _ (mem_Ioi.mp hp))).le

end Coin.Fixed
end PL01.Family
