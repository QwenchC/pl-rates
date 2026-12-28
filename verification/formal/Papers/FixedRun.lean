import Papers.FixedProduct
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

variable {J : Jobs}
def cost (N m : ℕ) := (grow N)^[m] (1:ℝ)
def Done (F : Smooth E) (N k : ℕ) (J : Jobs) :=
  ∀ o i, (o,i) ∈ J → included F N k o i
def result (N : ℕ) (r : ℝ) (J : Jobs) := cost N J.length*r^(exponent N J)

lemma cost_step (N m : ℕ) : cost N (m+1)=grow N (cost N m) := Function.iterate_succ_apply' _ _ _
lemma cost_pos (N m : ℕ) : 1 ≤ cost N m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [cost_step];exact ih.trans (grow_le _ _)

lemma result_step (N o i : ℕ) (r : ℝ) (J : Jobs) :
    result N r (J++[(o,i)])=grow N (cost N J.length)*r^(exponent N J*power (N-i)) := by
  simp [result,exp_add,cost_step,show exponent N [(o,i)]=power (N-i) by simp [exponent]]

lemma simple (F : Smooth E) (N : ℕ) : close F N 0 1=close F N 1 1 := by
  rw [close,visit,first_chain]
  rfl

lemma result_inc (h : Grid δ r k) (N o i : ℕ) (J : Jobs) :
    result N r J ≤ result N r (J++[(o,i)]) := by
  rw [result_step,result]
  have hb := exp_pos N J
  have hh : exponent N J*power (N-i) ≤ exponent N J :=
    mul_le_of_le_one_right hb.1.le (by linarith only [(power_range (N-i)).2])
  have hc : 0 ≤ cost N J.length := zero_le_one.trans (cost_pos N _)
  exact mul_le_mul (grow_le _ _) (Real.rpow_le_rpow_of_exponent_ge h.pos h.cap hh)
    (Real.rpow_nonneg h.pos.le _) (hc.trans (grow_le _ _))

lemma preceding (h : priorReady J o i) (hd : 0 ≤ d)
    (hg : ∀ a b, (a,b) ∈ J → close F N a b ≤ d) : near F N o i d := by
  by_cases he : o=i
  · subst o;exact prior_same hd F N i
  apply prior_close he
  rcases h with hx|hx|⟨rfl,rfl,hx⟩
  · contradiction
  · exact hg _ _ hx
  rw [show 2-1=(1:ℕ) by decide,simple]
  exact hg _ _ hx

namespace Scene
variable (m : Scene F N δ)
include m

theorem schedule_bound (h : Grid δ r k) (ord : Ordered N J)
    (run : Done F N k J) : ∀ a b, (a,b) ∈ J → close F N a b ≤ result N r J := by
  induction ord with
  | nil => simp
  | @next J o i _ hi ho hn hr hl ih =>
    have prev := ih (fun a b hh => run a b (List.mem_append.mpr (Or.inl hh)))
    have hu := h.pos
    have hc : 0 ≤ cost N J.length := zero_le_one.trans (cost_pos N _)
    have hp : 0 ≤ result N r J := by unfold result;positivity
    have he := exp_pos N J
    have hs : ready F N o i (result N r J) :=
      fun hx j hj ht => prev _ _ (hl hx j hj ht)
    have hg := m.propagate h (show exponent N J ∈ Icc (0:ℝ) 1 from ⟨he.1.le,he.2⟩)
      hc hi ho hn hs (preceding hr hp prev) (run _ _ (by simp))
    intro a b hq
    rcases List.mem_append.mp hq with hx|hx
    · exact (prev a b hx).trans (result_inc h N o i J)
    have ha := List.mem_singleton.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
    rw [result_step]
    exact hg

end Scene

end Coin.Fixed
end PL01.Family
