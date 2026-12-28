import Papers.SailMatrix
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι]
variable {M : Grid ι} {U V W : Vec ι} {i j : ι}

def mix (a b : ℝ) (U V : Vec ι) : Vec ι := fun i => a*U i+b*V i

lemma act_mix (M : Grid ι) (a b : ℝ) (U V : Vec ι) (i : ι) :
    act M (mix a b U V) i=a*act M U i+b*act M V i := by
  simp only [act,mix,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

lemma form_mix (M : Grid ι) (a b : ℝ) (U V W : Vec ι) :
    form M (mix a b U V) W=a*form M U W+b*form M V W := by
  simp only [form,mix,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

lemma symm.flip (h : symm M) (U V : Vec ι) : form M U V=form M V U := by
  simp only [form,act,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h i j]
  ring

lemma symm.mix (h : symm M) (a b : ℝ) (U V : Vec ι) :
    form M (mix a b U V) (mix a b U V)=a^2*form M U U+2*a*b*form M U V+b^2*form M V V := by
  rw [form_mix,h.flip U,h.flip V,form_mix,form_mix,h.flip V U]
  ring

variable [DecidableEq ι] {I : Finset ι}
lemma regular.pair (h : regular M I) (hv : ∀ i∈I,act M V i=t) :
    form M (coef M I) V=weightI M I*t := by
  rw [form,weightI,total,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i∈I
  · rw [hv i hi]
  rw [h.absent hi,zero_mul,zero_mul]

lemma regular.norm (h : regular M I) : form M (coef M I) (coef M I)=weightI M I := by
  simpa only [mul_one] using h.pair (t:=1) (V:=coef M I) (fun _ => h.active)

end PL01.Family.Coin.Fixed.Core.Saddle
