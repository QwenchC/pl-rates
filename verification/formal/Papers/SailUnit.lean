import Papers.SailForm
import Papers.SailVary
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}

structure Aligned (M : Grid ι) (δ : ℝ) (I : Finset ι) (A : Jet ι) : Prop where
  norm : form M A.v A.v=1
  active : ∀ i∈I, act M A.v i=A.t
  zero : ∀ i∈I, A.d i=0
  diff : ∀ i, A.t-act M A.v i=δ*A.d i

omit [DecidableEq ι] in
lemma Aligned.shrink (h : Aligned M δ I A) (hJ : J⊆I) : Aligned M δ J A :=
  ⟨h.norm,fun i hi => h.active i (hJ hi),fun i hi => h.zero i (hJ hi),h.diff⟩

lemma speed_square (hm : 0< mass M) : speed M^2*mass M=1 := by
  rw [speed,div_pow,sq_sqrt hm.le,one_pow,div_mul_cancel₀ _ hm.ne']

lemma first_act (hr : regular M Finset.univ) (i : ι) :
    act M (launch M).v i=speed M := by
  have h := hr.active (mem_univ i)
  simp only [launch,act] at *
  calc
    _ = speed M*∑ j,M i j*coef M Finset.univ j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [h,mul_one]

lemma first_unit (hr : regular M Finset.univ) (hm : 0< mass M) :
    Aligned M δ I (launch M) := by
  have h := hr.pair (V:=(launch M).v) (t:=speed M) (fun i _ => first_act hr i)
  refine ⟨?_,fun i _ => first_act hr i,fun _ _ => rfl,fun i => ?_⟩
  · have e : form M (launch M).v (launch M).v=speed M*form M (coef M Finset.univ) (launch M).v := by
      rw [form,form,mul_sum]
      exact sum_congr rfl fun j _ => mul_assoc _ _ _
    rw [e,h,←mass]
    linarith only [speed_square hm]
  rw [first_act hr]
  simp [launch]

lemma aim_eq (M : Grid ι) (I : Finset ι) (A : Jet ι) :
    aimed M I A=mix (1/denom M I A.t) (-(weightI M I*A.t)/denom M I A.t)
      (coef M I) A.v := by
  funext i
  rw [aimed,mix]
  ring

lemma fly_mix (M : Grid ι) (δ : ℝ) (I : Finset ι) (A : Jet ι) (x : ℝ) :
    (fly M δ I A x).v=mix (C (δ*freq M I A.t) x) (δ*S (δ*freq M I A.t) x) A.v (aimed M I A) := by
  funext i
  rw [fly_v,rot,mix]
  ring

lemma Axis.square (h : Axis M I t) : freq M I t^2=weightI M I/denom M I t :=
  sq_sqrt (div_pos h.wt h.dn).le

end PL01.Family.Coin.Fixed.Core.Saddle
