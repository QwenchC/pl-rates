import Papers.FixedPieces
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

def scale (N : ℕ) := coarse N+2*loose N+spanSize N
lemma scaling (N : ℕ) : coarse N ≤ scale N ∧ 2*loose N ≤ scale N ∧ spanSize N ≤ scale N := by
  unfold scale
  refine ⟨?_,?_,?_⟩ <;> linarith only [coarse_nn N,loose_nn N,span_nn N]

lemma scale_nonneg (N : ℕ) : 0 ≤ scale N := (coarse_nn N).trans (scaling N).1
def ready (F : Smooth E) (N o i : ℕ) (d : ℝ) :=
  mode o i=0 → ∀ j, i < j → j<N → close F N (i+1) j ≤ d

namespace Scene
variable (m : Scene F N δ)
include m

lemma coarse_cost : coarse N*δ ≤ scale N*√δ :=
  mul_le_mul (scaling N).1 m.err m.hp.le (scale_nonneg N)

lemma common {A : Table} (hh : costly F N A) :
    output F (ideal N) N ≤ output F A N+scale N*√δ := by
  change F.f 0-output F A N ≤ baseline N at hh
  linarith only [hh,m.bank.2.2,m.coarse_cost]

lemma left_over (hi : i<N) (hl : 1 ≤ l) (ht : l<N-i) :
    ⟪sectionG F N i l-sectionG F N i (l+1),partialSum F N (i+1)⟫ ≤ scale N*√δ := by
  rw [inner_sub_left,sectionG,sectionG]
  have hx := m.later (by omega : i+1 ≤ i+l) (by omega)
  have hy := m.later (by omega : i+1 ≤ i+(l+1)) (by omega)
  linarith only [(abs_le.mp hx).2,(abs_le.mp hy).1,
    mul_le_mul_of_nonneg_right (scaling N).2.1 m.root.1.le]

lemma trial (hi : 1 ≤ i) (hn : i<N) (ht : t ∈ Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (hs : ready F N o i d)
    (hh : costly F N (table N o i t)) :
    Trial F (N-i) δ d (scale N) (mode o i) (sectionG F N i) (sectionR F N i)
      (sectionT F N i) (stepTo F N o i t) (change F N o i t) (partialSum F N (i+1)) (whole F N) := by
  refine ⟨m.supports,(m.partial_bound (by omega : i+1 ≤ N+1)).trans (scaling N).2.2,
    hd,by omega,choice _ _,fun _ _ => rfl,fun _ _ => rfl,fun _ h => tail_cross F hn.le h,
    tail_zero F hn.le,fun _ hl h => tip_cross F hi hl h,?_,?_,?_,fun _ hl h => m.left_over hn hl h,
    ?_,?_⟩
  · intro l hl hv
    exact actual_shift F hi hl (by omega) o t
  · intro l hl
    rw [sectionT,sectionT,←Nat.add_assoc]
    exact (m.adjacent (by omega : i+l<N)).trans m.coarse_cost
  · intro he l hl hv
    have hb := hs he (i+l) (by omega) (by omega)
    rw [close,visit,group (by omega : 1 ≤ i+1) (by omega : i+1 ≤ i+l)] at hb
    exact hb
  · intro l _ hv
    have hD := m.mass (by omega : i+l ≤ N) (m.size (narrow_table ht N o i)
      (by omega : i+l ≤ N)).1 (P:=change F N o i t l) rfl
    exact le_trans (sub_le_sub_left m.coarse_cost _) hD
  rw [sectionT,stepTo,Nat.add_sub_of_le hn.le]
  exact m.common hh

end Scene

end Coin.Fixed
end PL01.Family
