import Papers.MastLagrange
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

open Module Oracle Oracle.Ill.Batch Steps

namespace Couple
variable (K : Couple N (N/2))

def multiplier (δ : ℝ) := √2*(K.row δ).t*earn (K.block δ)

lemma multiplier0 : K.multiplier 0=4*weight N^2 := by
  rw [multiplier,K.initial_eq,earn_ref K.npos,K.time0,←sq,sq_sqrt (by norm_num)]
  ring

lemma multiplier_analytic : AnalyticAt ℝ K.multiplier 0 :=
  ((contDiffAt_const.mul K.varies.t).mul (earn_cda K.analytic)).analyticAt

lemma calibrated :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),AtPoint K.test (K.block δ) δ (K.row δ) := by
  filter_upwards [K.points,K.fits,K.active] with δ h g t
  exact ⟨K.hk,h,g,t⟩

/-- All unknowns are analytic at zero. The multiplier corresponds to
F = (√(2 E) − T*) / √2 itself. Directions use one entry per symmetric
pair of the Gram matrix, and the lower triangle of the increment table. -/
theorem equations :
    AnalyticAt ℝ K.scheme 0 ∧ AnalyticAt ℝ K.mat 0 ∧ AnalyticAt ℝ K.multiplier 0 ∧
    K.scheme 0=base N ∧ K.mat 0=seed N ∧ K.multiplier 0=4*weight N^2 ∧
    ∀ᶠ δ in 𝓝[>] (0:ℝ),testF (K.block δ) K.test δ 0=0 ∧
      HasFDerivAt (fun x => expense (K.block δ) x+K.multiplier δ*testF (K.block δ) K.test δ x)
        (0 : Directions N →L[ℝ] ℝ) 0 :=
  ⟨K.d_cda.analyticAt,K.mat_cda.analyticAt,K.multiplier_analytic,K.table0,K.matrix0,
    K.multiplier0,K.calibrated.mono fun _ h => ⟨h.active,h.normalized_derivative⟩⟩

universe u₁
structure ExactAt (p δ : ℝ) : Prop where
  param : 0<δ ∧ p=δ^2/(1+δ^2)
  exact_value : detValue p N=1-δ^2*meanLoss (K.scheme δ) (K.mat δ)
  one_table : Wm p N 1=detValue p N
  upper : ∀ (E : Type u₁) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : Smooth E), Model (δ^2) F → F.f 0=1 →
    output F (absolute (lift (K.scheme δ))) N≤detValue p N
  adaptive : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Alg E), (2*N+2≤finrank ℝ E ∨ (M []=0 ∧ 2*N+1≤finrank ℝ E) ∨
      (Spans M ∧ N+1≤finrank ℝ E)) →
      ∃ F : Smooth E, Model (δ^2) F ∧ F.f 0=1 ∧ detValue p N≤F.f (query F M N)
  active : testF (K.block δ) K.test δ 0=0
  stationary : HasFDerivAt
    (fun x => expense (K.block δ) x+K.multiplier δ*testF (K.block δ) K.test δ x)
    (0 : Directions N →L[ℝ] ℝ) 0

theorem optimal_small : ∀ᶠ p in 𝓝[>] (0:ℝ),∃ δ,ExactAt.{u₁} K p δ := by
  have h := (Play.fixed_budget K).and ((Germ.upper.{u₁} K.toGerm).and K.calibrated)
  filter_upwards [Steps.scale_event h] with p hp
  obtain ⟨δ,⟨⟨hv,hm,R,hr,hb⟩,hup,hs⟩,hd,_,he,_⟩ := hp
  have h₁ : detValue p N=K.value δ := he ▸ hv
  have h₂ : detValue p N=R.prize := by rw [h₁,Play.Schedule.prize,hr,hb];rfl
  refine ⟨δ,⟨hd,he⟩,?_,?_,?_,?_,hs.active,hs.normalized_derivative⟩
  · rw [h₁,scheme,mat,hs.sat.score K.hk.le];rfl
  · rw [h₁,he,hm]
  · intro E _ _ _ F hF h₀
    rw [h₁]
    exact hup _ _ hF h₀
  intro E _ _ _ M hM
  have hG : Play.Lower R M := by
    rcases hM with h|⟨h,r⟩|⟨h,r⟩
    · exact Play.free R _ h
    · exact Play.zero_first R h r
    exact Play.in_span R h r
  rw [h₂,←hr]
  exact hG

end Couple

theorem deterministic (hn : 2≤N) :
    ∃ K : Couple N (N/2), AnalyticAt ℝ K.scheme 0 ∧ K.scheme 0=base N ∧
      ∀ᶠ p in 𝓝[>] (0:ℝ), ∃ δ, Couple.ExactAt.{0} K p δ := by
  obtain ⟨K⟩ := couple hn (Steps.middle hn)
  exact ⟨K,K.d_cda.analyticAt,K.table0,K.optimal_small⟩

end PL01.Family.Coin.Fixed.Core.Star
