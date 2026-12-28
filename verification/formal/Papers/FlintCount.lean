import Papers.FlintPlay
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}
variable {K₀ : Couple N p.val} {T : Tail K₀}
universe u₁
open Interp
variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {Z : E}

def stream (D : Mat N) (T : Tail K₀) (δ : ℝ) (F : Smooth E) (X : E → ℝ → E) (x : ℝ) :=
  Saddle.rate (vectors F D) (K₀.mat δ) δ (Star.high δ F D p.val)
    (gapsAt p.val F D) (K₀.row δ).t (traceX p.val δ F X D) (group N p.val) (T.start δ) x
def atSlack (T : Tail K₀) (δ : ℝ) (F : Smooth E) (X : E → ℝ → E) (D : Mat N) (x : ℝ) :=
  slack K₀ δ F X D (T.atStep δ x) p

namespace Play
variable (S : Play T q δ L F X)
include S

lemma step_cost (D : Mat N) (hx : x∈Set.Icc (0:ℝ) (T.span δ)) :
    0≤book K₀ δ F X D 0 0 (T.atStep δ x) := by
  have hh := S.data.pt.price
  exact (S.data.arc.part hx).nonneg (S.trial D) (fun _ => (hh.first _).le)
    (S.data.arc.le_end S.data.dt hx)

lemma less (D : Mat N) (hx : x∈Set.Icc (0:ℝ) (T.span δ)) :
    book K₀ δ F X D 0 0 (T.atStep δ x)≤L*space K₀ δ F D := by
  have h := S.data.arc.mono (S.trial D) (Z:=0) (c:=0) le_rfl (by simp)
    hx (Set.right_mem_Icc.mpr S.data.h.le) hx.2
  change _ ≤ book K₀ δ F X D 0 0 (T.atStep δ (T.span δ)) at h
  rw [←S.data.stop] at h
  exact h.trans (S.total_cost D)

lemma wall_pos (D : Mat N) (hx : x∈Set.Icc (0:ℝ) (T.span δ)) (i : Ix N) :
    0≤ slack K₀ δ F X D (T.atStep δ x) i :=
  (S.trial D).nn ((S.data.arc.part hx).tp S.data.dt).le
    (S.data.arc.le_end S.data.dt hx) i

lemma rate_le (D : Mat N) (hx : x∈Set.Icc (0:ℝ) (T.span δ)) :
    δ/L*(1/L)*atSlack T δ F X D x≤ stream D T δ F X x := by
  have h₀ (i : Ix N) : 0≤weights K₀ δ i := by
    by_cases he : i∈group N p.val
    · exact (S.data.one_pos _ he).le
    exact (S.data.arc.good.axis.reg.absent he).ge
  have h₁ := S.data.dt
  have h₂ := S.data.lp
  have h₃ := S.data.intensity hx
  have h₄ := S.data.one_small _ S.data.pi
  have h₅ := S.wall_pos D hx p
  rw [mul_assoc]
  refine mul_le_mul h₃ ?_ (mul_nonneg (by positivity) h₅) ((div_pos h₁ h₂).le.trans h₃)
  refine le_trans (mul_le_mul_of_nonneg_right h₄ h₅) ?_
  exact single_le_sum (f:=fun i => weights K₀ δ i*slack K₀ δ F X D (T.atStep δ x) i)
    (fun j _ => mul_nonneg (h₀ j) (S.wall_pos D hx j)) (mem_univ _)

end Play

end PL01.Family.Coin.Fixed.Core.Star.Fair
