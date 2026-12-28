import Papers.FixedPool
import Family.YView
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

open Relative
def scaled (F : Smooth E) (hc : 0<c) := View.model F 0 hc (LinearIsometryEquiv.refl ℝ E)

lemma scaled_f (F : Smooth E) (hc : 0<c) (x : E) :
    (scaled F hc).f x=F.f (c • x)/c^2 := by simp [scaled,View.model,View.point]

lemma scaled_g (F : Smooth E) (hc : 0<c) (x : E) :
    negGrad (scaled F hc) x=c⁻¹ • negGrad F (c • x) := by
  simp [negGrad,scaled,View.model,View.point]
  rfl

lemma transformed (h : Model a F) (hc : 0<c) : Model a (scaled F hc) := by
  refine ⟨fun x y => View.support hc _ x y _ (h.1 _ _),?_,?_,?_⟩
  · intro x
    rw [scaled_f,scaled,View.energy hc,div_pow,←mul_div_assoc]
    simp [View.point]
    exact div_le_div_of_nonneg_right (h.2.1 _) (sq_nonneg c)
  · rintro _ ⟨x,rfl⟩
    rw [scaled_f]
    exact div_nonneg (h.2.2.1 (mem_range_self _)) (sq_nonneg _)
  intro b hb
  have ht : b*c^2 ≤ 0 := by
    apply h.2.2.2
    rintro _ ⟨x,rfl⟩
    have he := hb (mem_range_self (f:=(scaled F hc).f) (c⁻¹ • x))
    rwa [scaled_f,smul_inv_smul₀ hc.ne',le_div_iff₀ (by positivity)] at he
  exact nonpos_of_mul_nonpos_left ht (by positivity)

lemma scaled_sites (F : Smooth E) (hc : 0<c) (A : Table) (i : ℕ) :
    c • site (scaled F hc) A i=site F A i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [played,played,place,place,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [smul_comm,gradients,scaled_g,ih j (Finset.mem_range.mp hj),smul_inv_smul₀ hc.ne']
    rfl

lemma scaled_out (F : Smooth E) (hc : 0<c) (A : Table) (N : ℕ) :
    output (scaled F hc) A N=output F A N/c^2 := by
  rw [output,scaled_f,scaled_sites,output]

end Coin.Fixed
end PL01.Family
