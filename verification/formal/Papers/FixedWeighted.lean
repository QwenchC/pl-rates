import Papers.FixedTest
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

variable {N : ℕ} {G H M T S : ℕ → E}

omit [CompleteSpace E] in
lemma aggregate (hN : 0<N) (G : ℕ → E) (v : E)
    (h : ∀ j ≤ N, a ≤ b+⟪G j,v⟫) :
    weight N*a ≤ weight N*b+⟪center N G,v⟫ := by
  have hv := Finset.sum_le_sum (s:=Finset.range (N+1)) (fun j hj =>
    mul_le_mul_of_nonneg_left (h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      (show 0 ≤ wt N j by linarith only [(wt_bound N j).1]))
  simp only [center,front,sum_inner,real_inner_smul_left]
  simpa only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,sum_weights hN] using hv

omit [CompleteSpace E] in
lemma switched (hN : 0<N) (G : ℕ → E) (v : E) (hi : i ≤ N)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (h : ∀ j ≤ N, a ≤ b+⟪G j,v⟫)
    (hx : a ≤ b+⟪X,v⟫) :
    weight N*a ≤ weight N*b+⟪center N G+t • (X-G i),v⟫ := by
  have hv : ∀ j ∈ Finset.range (N+1), wt N j*a ≤ wt N j*(b+⟪G j,v⟫)+
      (if j=i then t*(⟪X,v⟫-⟪G i,v⟫) else 0) := by
    intro j hj
    have hh := h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    by_cases he : j=i
    · subst j
      rw [ite_eq_left rfl]
      linarith only [mul_le_mul_of_nonneg_left hh
        (sub_nonneg.mpr (ht.2.trans (wt_bound N i).1)),mul_le_mul_of_nonneg_left hx ht.1]
    rw [ite_eq_right he,add_zero]
    exact mul_le_mul_of_nonneg_left hh (by linarith only [(wt_bound N j).1])
  have hu := Finset.sum_le_sum hv
  rw [inner_add_left,real_inner_smul_left,inner_sub_left,center,front,sum_inner]
  simpa [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,sum_weights hN,
    Finset.mem_range,hi,real_inner_smul_left,add_assoc] using hu

lemma collects (hN : 0<N) (T : ℕ → E) (hb : ∀ i ≤ N, fee F x (T i) ≤ b) :
    Tested F x (center N (negGrad F ∘ T)) (weight N) (weight N*b) :=
  fun v _ h => aggregate hN _ v (fun i hi => (h _).trans (add_le_add (hb i hi) le_rfl))

lemma exchanges (hN : 0<N) (T : ℕ → E) (hb : ∀ i ≤ N, fee F x (T i) ≤ b)
    (hi : i ≤ N) (ht : t ∈ Icc (0:ℝ) (1/2)) (hy : fee F x y ≤ b) :
    Tested F x (center N (negGrad F ∘ T)+t • (negGrad F y-negGrad F (T i))) (weight N)
      (weight N*b) :=
  fun v _ h => switched hN _ v hi ht (fun j hj =>
    (h _).trans (add_le_add (hb j hj) le_rfl)) ((h _).trans (add_le_add hy le_rfl))

end Coin.Fixed
end PL01.Family
