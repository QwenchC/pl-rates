import Papers.Policy
import Papers.BridgeFill
/-! Closed two-point inequalities for the graph in time / mass / price space. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}

abbrev Entry (E ι : Type*) := ℝ × (ι → ℝ) × E
def amount (m : ι → ℝ) := ∑ i,m i
def stamp (A : Entry E ι) := A.1+amount A.2.1

variable {A B C D : Entry E ι} {K : ℝ}

structure Step (P : Arena E ι) (X : ℝ → E) (δ K : ℝ) (A B : Entry E ι) : Prop where
  start : 0 ≤ A.1
  stop : B.1 ≤ P.T
  time : A.1 ≤ B.1
  grow : ∀ i, A.2.1 i ≤ B.2.1 i
  cost : ‖B.2.2-A.2.2‖ ≤ K*(amount B.2.1-amount A.2.1)
  active : ∀ i, (δ-P.slack i A.1 (X A.1)-(K+P.a*P.T)*(B.1-A.1))*
    (B.2.1 i-A.2.1 i) ≤ 0
  drift : ∀ z, ⟪B.2.2-A.2.2,z⟫ ≤ ∑ i,
    (⟪P.normal i (X A.1),z⟫+P.l*(B.1-A.1)*‖z‖)*(B.2.1 i-A.2.1 i)
  policy : ∀ z, ‖z‖ ≤ 1 → (B.1-A.1)*(⟪A.2.2,z⟫-‖z‖) ≤
    ⟪A.2.2,X B.1-X A.1⟫-‖X B.1-X A.1‖+
    K*(2*(B.1-A.1))*(amount B.2.1-amount A.2.1)

namespace Step
variable (h : Step P X δ K A B)
include h

lemma sum_up : amount A.2.1 ≤ amount B.2.1 :=
  Finset.sum_le_sum fun i _ => h.grow i

lemma up : stamp A ≤ stamp B := add_le_add h.time h.sum_up

lemma component (i : ι) :
    B.2.1 i-A.2.1 i ≤ amount B.2.1-amount A.2.1 := by
  rw [amount,amount,← Finset.sum_sub_distrib]
  exact Finset.single_le_sum (f:=fun j => B.2.1 j-A.2.1 j)
    (fun j _ => sub_nonneg.mpr (h.grow j)) (Finset.mem_univ i)

lemma length (hn : 0 ≤ K) : ‖B-A‖ ≤ (1+K)*(stamp B-stamp A) := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h.time)]
  have he : 0 ≤ stamp B-stamp A := sub_nonneg.mpr h.up
  have hi : stamp B-stamp A ≤ (1+K)*(stamp B-stamp A) :=
    le_mul_of_one_le_left he (by linarith)
  refine max_le (le_trans ?_ hi) (max_le (le_trans ?_ hi) ?_)
  · unfold stamp;linarith [h.sum_up]
  · apply (pi_norm_le_iff_of_nonneg he).mpr
    intro i;rw [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (h.grow i))]
    unfold stamp;linarith [h.time,h.component i]
  apply h.cost.trans
  unfold stamp
  linarith [h.time,h.sum_up,mul_le_mul_of_nonneg_left h.time hn]

lemma eq (hn : 0 ≤ K) (he : stamp A=stamp B) : A=B := by
  have hs := h.length hn
  rw [he,sub_self,mul_zero] at hs
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hs (norm_nonneg _)))).symm

omit h in
lemma refl (P : Arena E ι) (X : ℝ → E) (δ K : ℝ) (A : Entry E ι) (ha : A.1 ∈ Icc 0 P.T) :
    Step P X δ K A A := by
  exact ⟨ha.1,ha.2,le_rfl,fun _ => le_rfl,by simp,by simp,by simp,by simp⟩
end Step

end PL01.Family.Interp.Billiard
