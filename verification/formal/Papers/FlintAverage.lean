import Papers.FlintCount
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}

open MeasureTheory

lemma primitive {F : ℝ → ℝ} (hu : 0≤u) (h : ContinuousOn F (Set.Icc 0 u)) :
    ∃ g : ℝ → ℝ,∀ x∈Set.Icc 0 u,HasDerivAt g (F x) x := by
  let P := fun x => min u (max 0 x)
  have hp : Continuous P := by unfold P;fun_prop
  have he : Continuous (F ∘ P) := h.comp_continuous hp
    fun _ => ⟨le_min hu (le_max_left _ _),min_le_left _ _⟩
  refine ⟨fun x => ∫ t in (0:ℝ)..x,(F ∘ P) t,?_⟩
  intro x hx
  have hd := intervalIntegral.integral_hasDerivAt_right (he.intervalIntegrable 0 x)
    he.stronglyMeasurable.stronglyMeasurableAtFilter he.continuousAt
  have hm : (F ∘ P) x=F x := by simp [P,max_eq_right hx.1,min_eq_right hx.2]
  rwa [hm] at hd

lemma average_pair {f g : ℝ → ℝ} (hc : ContinuousOn (fun t => f t+g t) (Set.Icc x y))
    (hxy : x≤y) {F G : ℝ → ℝ} (hf : ∀ t∈Set.Icc x y,HasDerivAt F (f t) t)
    (hg : ∀ t∈Set.Icc x y,HasDerivAt G (g t) t) :
    ∃ t∈Set.Icc x y,(y-x)*(f t+g t)≤F y-F x+(G y-G x) := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hxy) hc
  refine ⟨t,ht,?_⟩
  have he : MonotoneOn (fun s => F s+G s-s*(f t+g t)) (Set.Icc x y) := by
    apply rising
    intro s hs
    refine ⟨_,((hf s hs).add (hg s hs)).sub ((hasDerivAt_id' s).mul_const _),?_⟩
    rw [one_mul]
    exact sub_nonneg.mpr (hm hs)
  have hh := he (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
  linarith only [hh]

variable {K₀ : Couple N p.val} {T : Tail K₀}
universe u₁
open Interp
variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {Z : E}

namespace Play
variable (S : Play T q δ L F X)
include S

lemma at_cont (D : Mat N) : ContinuousOn (atSlack T δ F X D) (Set.Icc 0 (T.span δ)) := by
  have ht := S.data.arc
  have hr := S.trial D
  have hc : ContinuousOn (fun t => (T.atStep δ t).t) (Set.Icc 0 (T.span δ)) :=
    fun t _ => (time_d _ _ _ _ t).continuousAt.continuousWithinAt
  have hu := hc.div_const (K₀.row δ).t
  have hx : ContinuousOn (fun t => readX K₀ δ F X D (T.atStep δ t)) (Set.Icc 0 (T.span δ)) :=
    ContinuousOn.comp hr.lc hu (fun t h => ⟨div_nonneg ((ht.part h).tp S.data.dt).le hr.time.le,
      (div_le_one hr.time).mpr (ht.le_end S.data.dt h)⟩)
  exact ((continuousOn_const.add (continuousOn_const.inner hx)).sub
    (continuousOn_const.mul (continuousOn_const.sub (hu.pow 2)))).div_const δ
end Play

end PL01.Family.Coin.Fixed.Core.Star.Fair
