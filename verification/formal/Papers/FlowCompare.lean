import Papers.FlowVariance
/-! Uniform fourth-power error in two mesh sizes and two elapsed times. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Flow
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {a m t s u v r b x y : ℝ} {F : Smooth E} {S : Set (Site E)}
variable {P Q : ℕ → E × ℝ} {i j n : ℕ}
variable {K : Set (E × ℝ)} {U V Z W : E × ℝ}
omit [CompleteSpace E]

namespace Process
variable (H : Process a m t K P) (G : Process a m s K Q)
include H

lemma edge (i : ℕ) : ‖(P i).1-(P 0).1‖^2 ≤ 2*(i*t)*energy m (P 0) := by
  have ht := H.ht
  exact (H.loss i).2.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (H.nn i)) (by positivity))

include G
lemma majorant (e : P 0=Q 0) (i j : ℕ) :
    ‖(P i).1-(Q j).1‖^4 ≤ major t s (energy m (P 0)) i j := by
  induction i generalizing j with
  | zero =>
    refine major_edge H.ht G.ht (Nat.cast_nonneg _) (Nat.cast_nonneg _) (.inr ?_)
    rw [e,norm_sub_rev,Nat.cast_zero,zero_mul,sub_zero]
    exact G.edge _
  | succ i left =>
    induction j with
    | zero =>
      refine major_edge H.ht G.ht (Nat.cast_nonneg _) (Nat.cast_nonneg _) (.inl ?_)
      rw [← e,Nat.cast_zero,zero_mul,sub_zero]
      exact H.edge _
    | succ j right =>
      have hh := fourth H.ht G.ht H.ht' G.ht'
        (gap H.ht G.ht H.hm (H.link i) (G.link j))
      have hk := hh.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (left (j+1)) G.ht.le)
          (mul_le_mul_of_nonneg_left right H.ht.le)) (Real.exp_pos _).le)
      apply le_of_mul_le_mul_left _ (add_pos G.ht H.ht)
      push_cast at hk ⊢
      rwa [harmonic] at hk

theorem estimate (e : P 0=Q 0) (i j : ℕ) :
    ‖(P i).1-(Q j).1‖^4 ≤
      exp (4*(i*t+j*s))*(4*energy m (P 0)^2)*((i*t-j*s)^2+i*t*t+j*s*s) := by
  have ht := H.ht;have hs := G.ht
  have ht' : joint t s ≤ t := by unfold joint;rw [div_le_iff₀ (by positivity)];nlinarith
  have hs' : joint t s ≤ s := by unfold joint;rw [div_le_iff₀ (by positivity)];nlinarith
  apply (H.majorant G e i j).trans
  rw [major,scatter,show (i:ℝ)*t*t=i*t^2 by ring,show (j:ℝ)*s*s=j*s^2 by ring]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ?_) (by positivity)) (by positivity)
  linarith [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg i : (0:ℝ) ≤ i),
    mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
end Process

end PL01.Family.Interp.Flow
