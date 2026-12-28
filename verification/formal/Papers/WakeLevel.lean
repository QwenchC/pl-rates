import Papers.WakeCharges
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}
variable {N : Grid ι}

lemma launch_theta (hm : 0< mass M) : theta (launch M)=coef M Finset.univ := by
  funext i
  have h := one_div_pos.mpr (sqrt_pos.mpr hm)
  change 0< speed M at h
  rw [theta,launch]
  field_simp

lemma Route.even (R : Route M δ I A) : balance δ A=0 := by
  induction R with
  | start _ hm =>
    rw [balance,launch_theta hm]
    have hp : 0< speed M := one_div_pos.mpr (sqrt_pos.mpr hm)
    have e : speed M*mass M=1/speed M := by
      rw [eq_div_iff hp.ne']
      linarith only [speed_square hm]
    change speed M*mass M-1/speed M-δ*total (0 : Vec ι)=0
    rw [e]
    simp [total]
  | @step I J A h prev sub len leg ih =>
    have hh := still (g:=fun t => balance δ (fly M δ J A t)) len
      (fun t ht => balance_d leg.axis (leg.scale t ht).ne')
    simpa only [fly_zero,ih] using hh

lemma Route.pressure (R : Route M δ I A) (hd : 0<δ) (L : Leg M δ J A h)
    (hx : x∈Set.Icc (0:ℝ) h) : 0<price M δ J A x :=
  div_pos (mul_pos hd R.positive) (mul_pos L.axis.dn (sq_pos_of_pos (L.scale x hx)))

lemma Route.intensity (R : Route M δ I A) (hd : 0<δ) : 1/speed M≤A.L := by
  induction R with
  | start => exact le_rfl
  | @step I J A h prev sub len leg ih =>
    have h : MonotoneOn (fun x => (fly M δ J A x).L) (Set.Icc (0:ℝ) h) := by
      apply rising
      intro t ht
      have hr := prev.step sub ht.1 (leg.shorten ht.2)
      exact ⟨_,intensity_d leg.axis (leg.scale t ht).ne',
        (mul_pos (mul_pos (prev.pressure hd leg ht) leg.axis.wt) (hr.tp hd)).le⟩
    have e := h (Set.left_mem_Icc.mpr len) (Set.right_mem_Icc.mpr len) len
    simp only [fly_zero] at e
    exact ih.trans e

lemma Route.price_up (R : Route M δ I A) (hd : 0<δ) (i : ι) :
    coef M Finset.univ i≤ theta A i := by
  induction R with
  | start _ hm => rw [launch_theta hm]
  | @step I J A h prev sub len leg ih =>
    have he := Set.right_mem_Icc.mpr len
    rw [theta_eq leg.axis (leg.scale h he).ne']
    have hp : 0≤coef M J i := by
      by_cases hj : i∈J
      · exact (leg.dir _ hj).le
      exact (leg.axis.reg.absent hj).ge
    exact ih.trans (le_add_of_nonneg_right (mul_nonneg
      (div_nonneg (mul_nonneg (mul_pos hd prev.positive).le hp) leg.axis.dn.le)
      (div_nonneg (leg.s h he) (leg.scale h he).le)))

end PL01.Family.Coin.Fixed.Core.Saddle
