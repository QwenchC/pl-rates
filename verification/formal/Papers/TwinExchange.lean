import Papers.TwinSlope
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {R : Couple N p.val} {S : Device N i}

namespace EvenPair
variable (D₀ : EvenPair p i)
include D₀

lemma effect :
    turn p.val (panel p.val (base N) (exchange p))= -Core.width N p.val/(2*weight N) := by
  change dotV (revise (exchange p)) (origin N p.val)+
    dotV (share N) (gap p.val (base N) (exchange p))=_
  rw [D₀.weight_cancel,D₀.exchange_zero,add_zero]

lemma mixed (R : Couple N p.val) :
    Tendsto (fun δ => (quoteAt R.test (δ,issue p.val (R.block δ))
        (panel p.val (table (R.block δ)) (exchange p))-
        linearCash N (bill0 (matrix (R.block δ))) (panel p.val (table (R.block δ)) (exchange p)))/δ)
      (𝓝[>] (0:ℝ)) (𝓝 (-Core.width N p.val/(weight N*widthB N p.val))) := by
  let X := fun δ => issue p.val (R.block δ)
  let Y := fun δ => panel p.val (table (R.block δ)) (exchange p)
  have hx : Tendsto X (𝓝[>] (0:ℝ)) (𝓝 (typical N p.val)) :=
    ((continuousAt_snd (p:=atZero N p.val)).tendsto.comp (issue_limit R)).mono_left nhdsWithin_le_nhds
  have hy : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 (panel p.val (base N) (exchange p))) := by
    have h : ContinuousAt Y 0 := continuousAt_const.prodMk
      (gap_cda (table_cda R.analytic) (contDiffAt_const (c:=exchange p)) p.val).continuousAt
    simpa only [Y,R.initial_eq,table_initial] using
      h.continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
  have hs : ∀ᶠ δ in 𝓝[>] (0:ℝ),Clean p.val (X δ) ∧ Clean p.val (Y δ) :=
    Eventually.of_forall fun δ => ⟨⟨matrix_symm _ _,gap_pin _ _ _⟩,exchange_symm _,gap_pin _ _ _⟩
  obtain ⟨D,hD⟩ := strict_correction R.hn R.test
  have he := correction_d R.hn R.hk R.test
    (X:=panel p.val (base N) (exchange p)) ⟨exchange_symm _,gap_pin _ _ _⟩ hD
  have hh := q_limit R.hn R.test hx hy hs hD
  have e : D (0,panel p.val (base N) (exchange p))= -Core.width N p.val/(weight N*widthB N p.val) := by
    rw [he,D₀.effect]
    change _ + 4*_*drift (exchange p)=_
    rw [D₀.tangent]
    ring
  rw [e] at hh
  exact hh
end EvenPair

end PL01.Family.Coin.Fixed.Core.Star
