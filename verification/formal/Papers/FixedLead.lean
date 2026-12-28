import Papers.FixedCredit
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

variable {o : ℕ}

variable {s : ℕ}
variable {d : ℝ}

lemma test_budget (N : ℕ) (δ : ℝ) (hd : 0 ≤ d) :
    scale N*√δ ≤ tariff N*(√δ+d) ∧
    2*rangeError N*√δ ≤ tariff N*(√δ+d) ∧
    2*high N*d ≤ tariff N*(√δ+d) ∧
    scale N*(√δ+d) ≤ tariff N*(√δ+d) := by
  have ht := tariff_nn N
  have hs := sqrt_nonneg δ
  have hh : 2*high N ≤ tariff N := by linarith only [(tariff_other N).2,reach_nn N]
  exact ⟨mul_le_mul (tariff_scale N) (le_add_of_nonneg_right hd) hs ht,
    mul_le_mul (tariff_other N).1 (le_add_of_nonneg_right hd) hs ht,
    mul_le_mul hh (le_add_of_nonneg_left hs) hd ht,
    mul_le_mul_of_nonneg_right (tariff_scale N) (add_nonneg hs hd)⟩

namespace Scene
variable (m : Scene F N δ)
include m

lemma probe (hi : 1 ≤ i) (ho : o ≤ i) (hn : i<N) (ht : t ∈ Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (hs : ready F N o i d) (hp : near F N o i d)
    (hh : costly F N (table N o i t)) :
    Probe F (N-i) (tariff N*(√δ+d)) (mode o i) t (-bundle N o i (gp F N))
      (loc F N i) (stepTo F N o i t 0) (prior F N o i) (loc F N (i+1))
      (change F N o i t 0) (gp F N i) (gp F N (i+1)) (partialSum F N i)
      (rest F N i) (whole F N) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := test_budget N δ hd
  have hx := tariff_nn N
  have hT := m.size (narrow_table ht N o i) hn.le
  have hy : ‖stepTo F N o i t 0‖ ≤ high N := hT.1
  have hz := m.trial hi hn ht hd hs hh
  refine ⟨m.supports,by positivity,by omega,choice _ _,ht,start_move _ _ _ _ _,rfl,rfl,rfl,
    split_rest F hi hn,?_,m.prior_bill hi hn hp,(m.adjacent hn).trans (m.coarse_cost.trans h₁),
    ?_,?_,?_⟩
  · exact le_trans (sub_le_sub_left (m.coarse_cost.trans h₁) _) (m.mass hn.le hy rfl)
  · rw [inner_neg_right,neg_neg]
    exact ((le_abs_self _).trans (m.post le_rfl hn.le (by omega : i ≤ i+1) hn o)).trans h₂
  · rw [target_eq hi ho hn,gap_prior,change]
    exact ((le_abs_self _).trans (pair_cost (A:=gradients F (table N o i t) i)
      hT.2 (m.g_bound hn.le) (P:=negGrad F (prior F N o i)-gp F N (i-1)) hp)).trans h₃
  have hw := hz.valid.transfer
  exact hw.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h₄ (by norm_num))) (by positivity))

end Scene

end Coin.Fixed
end PL01.Family
