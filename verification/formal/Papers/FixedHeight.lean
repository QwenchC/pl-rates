import Papers.FixedCollapse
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

def levelLoss (N : ℕ) := (2*high N+reach N)^2/2+high N*(high N+reach N)
def meshError (N : ℕ) := baseline N*(1+levelLoss N+error N)

lemma level_nn (N : ℕ) : 0 ≤ levelLoss N :=
  add_nonneg (by positivity) (mul_nonneg (high_nn _) (add_nonneg (high_nn _) (reach_nn _)))
lemma mesh_nn (N : ℕ) : 0 ≤ meshError N :=
  mul_nonneg (by unfold baseline;positivity)
    (add_nonneg (add_nonneg zero_le_one (level_nn _)) (error_nn _))

lemma final_power (hn : 2 ≤ N) (h : Grid δ r k) :
    let v := r^(chi N/2)
    0<v ∧ v ≤ 1 ∧ √δ ≤ v ∧ v^2=r^(chi N) := by
  have hp := h.pos
  have he := chi_range hn
  have hs := he.1
  refine ⟨by positivity,Real.rpow_le_one h.pos.le h.cap (by positivity),?_,?_⟩
  · exact (residual hn h).1.trans (Real.rpow_le_rpow_of_exponent_ge h.pos h.cap
      (by linarith only [hs]))
  rw [←Real.rpow_mul_natCast h.pos.le]
  norm_num

namespace Scene
variable (m : Scene F N δ)
include m

lemma depth_bound : 1-δ^2*levelLoss N ≤ δ^2*credit F (visit F N 0 (N-1)) := by
  let x := visit F N 0 (N-1)
  have hh := Nat.sub_le N 1
  have hp : ‖x‖ ≤ high N+reach N :=
    (norm_sub_le _ _).trans (add_le_add (m.size (narrow N) hh).1 (m.bundle_bound hh 0))
  have hy : ‖negGrad F x‖ ≤ 2*high N+reach N := by
    have hf := neg_lip F x 0
    have ht := norm_sub_le_norm_sub_add_norm_sub (negGrad F x) (negGrad F 0) 0
    rw [sub_zero] at hf
    rw [sub_zero,sub_zero] at ht
    linarith only [ht,hf,hp,m.at_zero]
  have ht := (real_inner_le_norm (negGrad F 0) x).trans
    (mul_le_mul m.at_zero hp (norm_nonneg _) (high_nn N))
  have hb := rem_nonneg m.supports 0 x
  rw [rem,sub_zero] at hb
  have hl : F.f 0-levelLoss N ≤ credit F x := by
    rw [levelLoss,credit,real_inner_self_eq_norm_sq]
    linarith only [ht,hb,pow_le_pow_left₀ (norm_nonneg _) hy 2]
  rw [←m.norm,←mul_sub]
  exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)

end Scene

end Coin.Fixed
end PL01.Family
