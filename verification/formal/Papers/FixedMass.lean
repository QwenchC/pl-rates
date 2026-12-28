import Papers.FixedCone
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

lemma unit_pos (h : ∀ x ∈ cone ι r,a<g x) (hv : ∀ x ∈ S,g x ≤ a) (hn : S.Nonempty) :
    0<g (fun _ => 1) := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨M,hM⟩ := (Set.finite_range x).bddBelow
  let t := max r M+1
  have hl : M < t := (le_max_right _ _).trans_lt (lt_add_one _)
  have hr : r < t := (le_max_left _ _).trans_lt (lt_add_one _)
  have hu := h (fun _ => t) (fun _ => hr)
  let u := fun _ : ι => (1:ℝ)
  have hv' := nonnegative h (x-M • u)
    (fun i => by simp [u];exact hM (Set.mem_range_self i))
  rw [map_sub,map_smul,smul_eq_mul] at hv'
  rw [show (fun _ : ι => t)=t • u by ext;simp [u],map_smul,smul_eq_mul] at hu
  change 0 < g u
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr hl.le)
  linarith only [hu,hv',hv x hx]

variable [DecidableEq ι]
def price (g : StrongDual ℝ (ι → ℝ)) (i : ι) := g (Pi.single i 1)
lemma charges (g : StrongDual ℝ (ι → ℝ)) (x : ι → ℝ) :
    ∑ i,price g i*x i=g x := by
  have hx : ∑ i,x i • (Pi.single i (1:ℝ) : ι → ℝ)=x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = ∑ i, g (x i • (Pi.single i (1:ℝ) : ι → ℝ)) := by
      simp only [price,map_smul,smul_eq_mul,mul_comm]
    _ = _ := by rw [←map_sum,hx]

omit [Fintype ι] in
lemma charge_pos (h : ∀ x ∈ cone ι r,a<g x) (i : ι) : 0 ≤ price g i :=
  nonnegative h _ (fun j => by simp [Pi.single_apply]; split <;> norm_num)

lemma lottery (h : ∀ x ∈ cone ι r,a<g x) (hv : ∀ x ∈ S,g x ≤ a) (hn : S.Nonempty) :
    ∃ c : ι → ℝ, (∀ i,0 ≤ c i) ∧ ∑ i,c i=1 ∧ ∀ x ∈ S, ∑ i,c i*x i ≤ r := by
  let t := g (fun _ => 1)
  have ht : 0 < t := unit_pos h hv hn
  have hh : ∑ i,price g i=t := by simpa using charges g (fun _ => 1)
  refine ⟨fun i => price g i/t,fun i => div_nonneg (charge_pos h i) ht.le,?_,?_⟩
  · rw [←Finset.sum_div,hh,div_self ht.ne']
  intro x hx
  simp only [div_mul_eq_mul_div,←Finset.sum_div,charges]
  rw [div_le_iff₀ ht]
  have hr := on_edge h
  rw [←charges,←Finset.sum_mul,hh,mul_comm] at hr
  exact (hv x hx).trans hr

end Coin.Fixed
end PL01.Family
