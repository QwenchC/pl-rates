import Papers.WakeLevel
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

omit [DecidableEq ι] in
lemma mass_action (H : Aligned M δ I A) :
    δ*dotV (theta A) A.d=A.t*total (theta A)-A.L := by
  have e : δ*dotV (theta A) A.d=A.t*total (theta A)-A.L*form M A.v A.v := by
    simp only [dotV,total,form,mul_sum,←sum_sub_distrib,theta]
    refine sum_congr rfl fun i _ => ?_
    linear_combination -A.L*A.v i*H.diff i
  rwa [H.norm,mul_one] at e

lemma pay_d (hd : 0<δ) (K : Axis M I A.t) (hx : dilation M δ I A.t x≠0)
    (hr : Route M δ I (fly M δ I A x)) (hs : symm M) :
    HasDerivAt (fun t => δ*dotV (theta (fly M δ I A t)) (fly M δ I A t).gap)
      (dilation M δ I A.t x*((fly M δ I A x).t*total (theta (fly M δ I A x))-
        (fly M δ I A x).L)) x := by
  have he := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (theta_d K hx i).mul (gap_d hd K i x)
  rw [←mass_action (hr.aligned hs)]
  convert! he.const_mul δ using 1
  simp only [dotV,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i∈I
  · rw [hr.keep hs hi]
    ring
  rw [K.reg.absent hi]
  ring

lemma value_d (hd : 0<δ) (K : Axis M I A.t) (hx : dilation M δ I A.t x≠0)
    (hr : Route M δ I (fly M δ I A x)) (hs : symm M) :
    HasDerivAt (fun t => value δ M (fly M δ I A t)) 0 x := by
  convert! ((pay_d hd K hx hr hs).sub (((time_d M δ I A x).div_const 2).mul
    (total_first_d hx))).add ((charge_d M hd K hx).div_const 2) using 1
  rw [(hr.aligned hs).norm]
  have h := hr.even
  unfold balance at h
  linear_combination -dilation M δ I A.t x/2*h

theorem Route.equality (R : Route M δ I A) (hd : 0<δ) (hs : symm M) :
    δ*dotV (theta A) A.gap+charge M A/2=A.t/2*total A.first := by
  suffices value δ M A=0 by unfold value at this;linarith only [this]
  induction R with
  | start => simp [value,dotV,launch,total,charge]
  | @step I J A h prev sub len leg ih =>
    have he := still (g:=fun t => value δ M (fly M δ J A t)) len
      (fun t ht => value_d hd leg.axis (leg.scale t ht).ne'
        (prev.step sub ht.1 (leg.shorten ht.2)) hs)
    simpa only [fly_zero,ih] using he

end PL01.Family.Coin.Fixed.Core.Saddle
