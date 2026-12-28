import Papers.FixedCoarse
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

def off (N : ℕ) := coarse N+2*speed N*high N
lemma speed_nn (N : ℕ) : 0 ≤ speed N := by unfold speed high rise width; positivity
lemma off_nn (N : ℕ) : 0 ≤ off N := by
  have ht : 0 ≤ high N := by linarith only [high_lo N]
  have hc := coarse_nn N
  have hv := speed_nn N
  unfold off
  positivity

lemma two_signs (hp : 0<δ) (h : ∀ t : ℝ, |t|=√δ → t*a ≤ b*δ) : |a| ≤ b*√δ := by
  have hu := sqrt_pos.mpr hp
  have hl := h (-√δ) (by rw [abs_neg,abs_of_pos hu])
  have hr := h (√δ) (abs_of_pos hu)
  have he : b*√δ*√δ=b*δ := by rw [mul_assoc,←sq,sq_sqrt hp.le]
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hu <;> linarith only [hl,hr,he]

namespace Scene
variable (m : Scene F N δ)
include m

lemma perturb (hl : l<k) (hk : k ≤ N) (ht : |t|=√δ) :
    t*⟪gp F N k,gp F N l⟫ ≤ off N*δ := by
  let A := vary N k l t
  have hu : |t| ≤ 1 := by linarith only [ht,m.root.2]
  have hs := m.sweep k hk l hl t ht
  change F.f 0-output F A N ≤ baseline N at hs
  have hx : t*⟪gradients F A k,gradients F A l⟫ ≤ coarse N*δ := by
    have hh : baseline N-coarse N*δ ≤ ‖center N (gradients F A)‖^2 :=
      m.basic (varied N k l hu)
    have hv := base hl hk F t
    dsimp only at hv
    unfold A at *
    linarith only [hh,hv,hs,bills_pos m.supports (site F (vary N k l t)) N]
  let r := ⟪gradients F A k,gradients F A l⟫
  let s := ⟪gp F N k,gp F N l⟫
  have he : |t*(r-s)| ≤ δ*(2*speed N*high N) := by
    rw [abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (cross_change hl hk hu m.start_bound)
      (abs_nonneg t))
    rw [←mul_assoc,←sq,ht,sq_sqrt m.hp.le]
  change t*r ≤ _ at hx
  change t*s ≤ _
  unfold off
  linarith only [hx,(abs_le.mp he).1]

lemma apart (hl : l<k) (hk : k ≤ N) : |⟪gp F N k,gp F N l⟫| ≤ off N*√δ :=
  two_signs m.hp fun _ => m.perturb hl hk

lemma ortho (hi : i ≤ N) (hj : j ≤ N) (hne : i≠j) :
    |⟪gp F N i,gp F N j⟫| ≤ off N*√δ := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [real_inner_comm];exact m.apart h hj
  exact m.apart h hi

lemma mass (hi : i ≤ N) (hy : ‖y‖ ≤ high N) (hP : negGrad F y-gp F N i=P) :
    -‖P‖^2/4-coarse N*δ ≤ ⟪whole F N,P⟫ := by
  have ht := m.shifted hi hy (show (1:ℝ)/2 ∈ Icc 0 (1/2) by norm_num)
  rw [hP,norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (by norm_num : (0:ℝ) ≤ 1/2),real_inner_smul_right] at ht
  linarith only [ht,m.bank.2.1]

end Scene

end Coin.Fixed
end PL01.Family
