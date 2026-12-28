import Papers.FixedPrior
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

def tariff (N : ℕ) := scale N+2*rangeError N+reach N+2*high N

lemma high_nn (N : ℕ) : 0 ≤ high N := le_trans zero_le_one (high_lo N)
lemma tariff_scale (N : ℕ) : scale N ≤ tariff N := by
  unfold tariff
  linarith only [range_nn N,reach_nn N,high_nn N]
lemma tariff_other (N : ℕ) : 2*rangeError N ≤ tariff N ∧ 2*high N+reach N ≤ tariff N := by
  unfold tariff
  constructor <;> linarith only [scale_nonneg N,range_nn N,reach_nn N,high_nn N]
lemma tariff_nn (N : ℕ) : 0 ≤ tariff N := (scale_nonneg N).trans (tariff_scale N)

lemma prior_shift (F : Smooth E) (N o i : ℕ) :
    tip F (prior F N o i)-tip F (loc F N (i-1)) =
      negGrad F (prior F N o i)-gp F N (i-1)-early F N o i := by
  rw [←gap_prior F N o i]
  abel

lemma excess (h : Supports F) (x V : E) : fee F (x-V) x ≤
    ‖negGrad F (x-V)-negGrad F x‖*‖V‖ := by
  have hh := small_rem h x V
  rw [fee_eq] at hh
  linarith only [hh,sq_nonneg ‖negGrad F (x-V)-negGrad F x‖]

omit [CompleteSpace E] in
lemma pair_cost (ha : ‖A‖ ≤ high N) (hb : ‖B‖ ≤ high N) (hd : ‖P‖ ≤ d) :
    |⟪A-B,P⟫| ≤ 2*high N*d := by
  have hx : ‖A-B‖ ≤ 2*high N := by linarith only [norm_sub_le A B,ha,hb]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hx hd (norm_nonneg _) ((norm_nonneg _).trans hx))

namespace Scene
variable (m : Scene F N δ)
include m

lemma post (hi : i ≤ j) (hj : j ≤ N) (hk : i ≤ k) (hl : k ≤ N) (o : ℕ) :
    |⟪gp F N j-gp F N k,bundle N o i (gp F N)⟫| ≤ 2*rangeError N*√δ := by
  rw [inner_sub_left]
  exact (abs_sub _ _).trans (by linarith only [m.crossing hi hj o,m.crossing hk hl o])

lemma prior_bill (hi : 1 ≤ i) (ht : i<N) (h : near F N o i d) :
    fee F (prior F N o i) (loc F N i) ≤ tariff N*(√δ+d) := by
  let W := early F N o i
  let P := negGrad F (prior F N o i)-gp F N (i-1)
  have hh : ‖P‖ ≤ d := h
  have hd := (norm_nonneg _).trans hh
  have hm : ‖W‖ ≤ reach N ∧
      |⟪gp F N (i-1)-gp F N i,W⟫| ≤ 2*rangeError N*√δ := by
    unfold W early
    split
    · have := range_nn N
      rw [norm_zero,inner_zero_right,abs_zero]
      exact ⟨reach_nn N,by positivity⟩
    exact ⟨m.bundle_bound (by omega) o,m.post le_rfl (by omega) (by omega) ht.le o⟩
  have hx : fee F (prior F N o i) (loc F N (i-1)) ≤ d*reach N :=
    (excess m.supports _ _).trans
      (mul_le_mul hh hm.1 (norm_nonneg _) hd)
  have ha := m.adjacent (by omega : i-1<N)
  rw [Nat.sub_add_cancel hi] at ha
  have hz := next_support F (loc F N (i-1)) (prior F N o i) (loc F N i)
  rw [prior_shift,inner_sub_right] at hz
  change _ = _- (⟪gp F N (i-1)-gp F N i,P⟫-⟪gp F N (i-1)-gp F N i,W⟫) at hz
  have hv := pair_cost (m.g_bound (by omega : i-1 ≤ N)) (m.g_bound ht.le) hh
  unfold tariff
  linarith only [hz,hx,ha,m.coarse_cost,(abs_le.mp hv).1,(abs_le.mp hm.2).2,
    mul_nonneg hd (scale_nonneg N),mul_nonneg hd (range_nn N),mul_nonneg m.root.1.le
      (reach_nn N),mul_nonneg m.root.1.le (high_nn N)]

end Scene

end Coin.Fixed
end PL01.Family
