import Papers.SailLocal
import Papers.SailTheta
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}

/-- Each segment uses a subset of the remaining contact coordinates. -/
inductive Route (M : Grid ι) (δ : ℝ) : Finset ι → Jet ι → Prop where
  | start (reg : regular M Finset.univ) (pos : 0< mass M) : Route M δ Finset.univ (launch M)
  | step {I J : Finset ι} {A : Jet ι} {h : ℝ} (history : Route M δ I A)
      (sub : J⊆I) (len : 0≤h) (leg : Leg M δ J A h) : Route M δ J (fly M δ J A h)

lemma Route.aligned (H : Route M δ I A) (hs : symm M) : Aligned M δ I A := by
  induction H with
  | start hr hm => exact first_unit hr hm
  | step _ sub _ leg ih => exact fly_unit (ih.shrink sub) leg.axis hs _

lemma Route.positive (H : Route M δ I A) : 0<A.L := by
  induction H with
  | start _ hm => exact one_div_pos.mpr (one_div_pos.mpr (sqrt_pos.mpr hm))
  | step _ _ len leg ih => exact div_pos ih (leg.scale _ (Set.right_mem_Icc.mpr len))

lemma Route.time (H : Route M δ I A) : A.t=speed M+δ*A.len := by
  induction H with
  | start => simp [launch]
  | step _ _ _ _ ih => rw [fly_time];linear_combination ih


lemma Route.keep (H : Route M δ I A) (hs : symm M) (hi : i∈I) : A.gap i=0 := by
  induction H with
  | start => rfl
  | @step I J A h hist sub _ leg ih =>
    have H := (hist.aligned hs).shrink sub
    have e := aim_active H leg.axis hi
    simp only [fly,ih (sub hi),H.zero i hi,e,moment]
    ring

lemma Route.dnn (H : Route M δ I A) (hs : symm M) (i : ι) : 0≤A.d i := by
  induction H with
  | start => exact le_rfl
  | @step I J A h hist sub len leg ih =>
    by_cases hi : i∈J
    · exact ((fly_unit ((hist.aligned hs).shrink sub) leg.axis hs h).zero i hi).ge
    have hx := Set.right_mem_Icc.mpr len
    exact add_nonneg (mul_nonneg ih (leg.c h hx).le) (mul_nonneg (leg.drift i hi).le (leg.s h hx))

end PL01.Family.Coin.Fixed.Core.Saddle
