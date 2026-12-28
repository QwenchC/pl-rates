import Papers.FlintCharge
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

def factor (L : ℝ) := 2*L^2*cost L

lemma solve_two (hl : 0<L) (hd : 1≤L*(a*v-b*u))
    (ha : |a|≤L) (hb : |b|≤L) (hu : |u|≤L) (hv : |v|≤L)
    (h₁ : |a*x+b*y|≤ s) (h₂ : |u*x+v*y|≤ s) :
    |x|≤2*L^2*s ∧ |y|≤2*L^2*s := by
  have hh (z c d : ℝ) (hc : |c|≤L) (he : |d|≤L)
      (h : (a*v-b*u)*z=c*(a*x+b*y)-d*(u*x+v*y)) : |z|≤2*L^2*s := by
    have h₃ : 0<a*v-b*u := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hd) hl.le
    have h₄ := mul_le_mul hc h₁ (abs_nonneg _) hl.le
    have h₅ := mul_le_mul he h₂ (abs_nonneg _) hl.le
    have h₆ := abs_sub (c*(a*x+b*y)) (d*(u*x+v*y))
    rw [←h,abs_mul,abs_of_pos h₃,abs_mul,abs_mul] at h₆
    linarith only [mul_le_mul_of_nonneg_right hd (abs_nonneg z),
      mul_le_mul_of_nonneg_left (h₆.trans (add_le_add h₄ h₅)) hl.le]
  exact ⟨hh x v b hv hb (by ring), hh y (-u) (-a) (by rwa [abs_neg]) (by rwa [abs_neg]) (by ring)⟩

lemma dot_leg (he : K₀.row δ=T.atStep δ (T.span δ)) (x : ℝ) (F : Smooth E) (D H : Mat N) :
    dot F D H p H (T.leg δ x)=T.one δ x*dot F D H p H (T.start δ).v+
      T.two δ x*(δ*dot F D H p H (T.slope δ)) := by
  rw [show T.leg δ x=T.one δ x • (T.start δ).v+(δ*T.two δ x) • T.slope δ from
    funext (T.leg_eq he x),dot_add]
  ring

namespace Duo
variable (U : Duo T q δ L β τ F X D H)
include U

lemma split_dot :
    |dot F D H p H (T.start δ).v|≤factor L*basis K₀ δ L τ F D H ∧
    |δ*dot F D H p H (T.slope δ)|≤factor L*basis K₀ δ L τ F D H := by
  obtain ⟨x,hx,h₁⟩ := U.dots (a:=0) (b:=1/4) le_rfl (by norm_num) (by norm_num)
  obtain ⟨y,hy,h₂⟩ := U.dots (a:=1/2) (b:=3/4) (by norm_num) (by norm_num) (by norm_num)
  have h := U.data.box
  have ax : x∈Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc le_rfl (by norm_num) hx
  have ay : y∈Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc (by norm_num) (by norm_num) hy
  rw [dot_leg U.data.stop] at h₁ h₂
  rw [factor,mul_assoc (2*L^2)]
  exact solve_two U.data.lp (h.det _ hx _ hy) (h.one _ ax) (h.two _ ax) (h.one _ ay) (h.two _ ay) h₁ h₂
end Duo

end PL01.Family.Coin.Fixed.Core.Star.Fair
