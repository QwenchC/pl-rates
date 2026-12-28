import Papers.WakeScoreCont
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : ι → E} {Z : E} {P : ℝ → E}

variable {T : ℝ} {H : Vec ι} {X : ℝ → E}
variable {N : Grid ι}

def rate (G : ι → E) (M : Grid ι) (δ T : ℝ) (H : Vec ι) (τ : ℝ) (X : ℝ → E)
    (I : Finset ι) (A : Jet ι) (x : ℝ) :=
  let B := fly M δ I A x
  price M δ I A x*dotV (coef M I) (slack G δ T H τ (X (B.t/τ)) B)

namespace Segment
variable (D : Segment M δ I A h τ) (K : Trial G N δ T H X τ)
include D K

lemma rate_nn (hx : x∈Set.Icc (0:ℝ) h) : 0≤rate G M δ T H τ X I A x := by
  refine mul_nonneg (D.origin.choose_spec.1.pressure K.scale D.good hx).le
    (sum_nonneg fun i _ => mul_nonneg ?_ (K.nn ((D.part hx).tp K.scale).le (D.le_end K.scale hx) i))
  by_cases hi : i∈I
  · exact (D.good.dir i hi).le
  exact (D.good.axis.reg.absent hi).ge

theorem progress (hc : 0≤c) (hz : ‖Z‖^2≤2*c*(1/speed M))
    {F g : ℝ → ℝ} (hf : ∀ x∈Set.Icc (0:ℝ) h,HasDerivAt F (g x) x)
    (hg : ∀ x∈Set.Icc (0:ℝ) h,g x≤rate G M δ T H τ X I A x)
    (ha : a∈Set.Icc (0:ℝ) h) (hb : b∈Set.Icc (0:ℝ) h) (hab : a≤b) :
    score G N δ T H τ X Z c (fly M δ I A a)-F a ≤ score G N δ T H τ X Z c (fly M δ I A b)-F b := by
  have hs := Set.Icc_subset_Icc ha.1 hb.2
  have ht : ContinuousOn F (Set.Icc 0 h) := fun _ e => (hf _ e).continuousAt.continuousWithinAt
  refine touch (U:=fun t => (fly M δ I A t).t)
    (((D.score_cont K Z c).sub ht).mono hs) ?_ hab
  intro x hx
  have e := hs (Set.Ico_subset_Icc_self hx)
  let Y := X ((fly M δ I A x).t/τ)
  have hX := D.part e
  have hm := K.loss_d D.good.axis (D.good.scale _ e).ne' hX Y Z c
  refine ⟨_,fun y => tax G δ T τ Z (fly M δ I A y),_,_,
    hm.sub (hf _ e),time_d M δ I A x,D.tax_cont G T Z e,?_,?_⟩
  · have h₁ := K.slope_cost hX (hz.trans (mul_le_mul_of_nonneg_left
      (hX.intensity K.scale) (mul_nonneg (by norm_num) hc)))
    have h₂ := hg x e
    unfold rate at h₂
    have h₃ := D.good.scale x e
    unfold Y
    linear_combination dilation M δ I A.t x*h₁+h₂
  intro y hy
  have e' := hs (show y∈Set.Icc a b from ⟨hx.1.trans hy.1.le,hy.2⟩)
  have h₁ := K.slope_move (hX.tp K.scale).le
    ((D.good.inc K.scale).monotoneOn e e' hy.1.le) (D.le_end K.scale e') Z
  have h₂ := variation G N δ T H τ Y (X ((fly M δ I A y).t/τ)) Z c (fly M δ I A y)
  unfold score
  unfold Y at *
  simp only [Pi.sub_apply]
  linarith only [h₁,h₂]
end Segment

end PL01.Family.Coin.Fixed.Core.Saddle
