import Papers.SailLevels
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}
variable {xs ys : List ι} {H : Vec ι}

lemma width_step (hu : ∀ i,0<U i) (hh : ∀ i,0≤H i)
    (hl : ∀ i∈I,H i≤peak H xs) (hr : ∀ i∉I,H j≤H i) (hs : peak H xs≤H j)
    (_hj : j∉I) :
    (duration U H j^2-peak (duration U H) xs^2)/2=
    denom (diag U) I (speed (diag U))*(H j-peak H xs) := by
  have hp : 0< total U := sum_pos' (fun i _ => (hu i).le) ⟨j,mem_univ _,hu j⟩
  rw [duration_pow hu hh,duration_peak hu hh,denom,speed,mass_diag hu,div_pow,sq_sqrt hp.le]
  field_simp
  linear_combination clip_step hu hs hl hr

lemma balance_step (hd : 0<d) (he : (r^2-s^2)/2=d*(p-q))
    (hk : k=1/d) :
    a+(b*(r-s)+k*((r-s)^2/2))+(b+k*(r-s))*s=a+b*r+(p-q) := by
  rw [hk]
  field_simp
  linear_combination 2*he

lemma diag_rate (hu : ∀ i,0<U i) (ht : A.t=speed (diag U)) (hv : A.v=(launch (diag U)).v)
    (hn : 0<denom (diag U) I A.t) (hi : i∈I) :
    1-act (diag U) (aimed (diag U) I A) i=0 := by
  rw [aim_eq,act_mix,(regular_diag hu I).active hi,hv,first_act (regular_diag hu _),←ht]
  generalize he : denom (diag U) I A.t=d at hn ⊢
  field_simp
  rw [←he,denom]
  ring

lemma shift_0 (M : Grid ι) (I : Finset ι) (A : Jet ι) (i : ι) (x y : ℝ) :
    (fly M 0 I A (x-y)).gap i+(fly M 0 I A (x-y)).d i*y=
      A.gap i+(A.d i*(x-y)+(1-act M (aimed M I A) i)*((x-y)^2/2))+
        (A.d i+(1-act M (aimed M I A) i)*(x-y))*y := by
  simp [fly]

def balanceAt (H : Vec ι) (A : Jet ι) (z r : ℝ) :=
  ∀ i,A.gap i+A.d i*z=H i-min (H i) r

lemma forward_balance (hu : ∀ i,0<U i) (hh : ∀ i,0≤H i)
    (hl : ∀ i∈I,H i≤peak H xs) (hr : ∀ i∉I,H j≤H i) (hs : peak H xs≤H j)
    (hj : j∉I) (ht : A.t=speed (diag U)) (hv : A.v=(launch (diag U)).v)
    (hn : 0<denom (diag U) I A.t)
    (hb : balanceAt H A (duration U H j) (H j)) :
    balanceAt H (fly (diag U) 0 I A (duration U H j-peak (duration U H) xs))
      (peak (duration U H) xs) (peak H xs) := by
  intro i
  have h := hb i
  rw [shift_0]
  by_cases hi : i∈I
  · rw [diag_rate hu ht hv hn hi,min_eq_left (hl _ hi)]
    rw [min_eq_left ((hl _ hi).trans hs)] at h
    linear_combination h
  have e := width_step hu hh hl hr hs hj
  rw [←ht] at e
  rw [balance_step hn e (diag_aim hu hv hi ht hn),h,min_eq_right (hr _ hi),
    min_eq_right (hs.trans (hr _ hi))]
  ring

end PL01.Family.Coin.Fixed.Core.Saddle
