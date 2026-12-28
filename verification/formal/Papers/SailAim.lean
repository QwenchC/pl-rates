import Papers.SailUnit
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}

variable (H : Aligned M δ I A) (K : Axis M I A.t)
include H K

lemma aim_orth :
    form M (aimed M I A) A.v=0 := by
  rw [aim_eq,form_mix,K.reg.pair H.active,H.norm]
  ring

lemma aim_norm (hs : symm M) : form M (aimed M I A) (aimed M I A)=freq M I A.t^2 := by
  have hn := K.dn
  rw [aim_eq,hs.mix,K.reg.norm,K.reg.pair H.active,H.norm,K.square]
  generalize he : denom M I A.t=d at hn ⊢
  field_simp
  rw [←he,denom]
  ring

lemma aim_active (hi : i∈I) :
    act M (aimed M I A) i=1 := by
  have hn := K.dn
  rw [aim_eq,act_mix,K.reg.active hi,H.active i hi]
  generalize he : denom M I A.t=d at hn ⊢
  field_simp
  rw [←he,denom]
  ring

lemma fly_unit (hs : symm M) (x : ℝ) : Aligned M δ I (fly M δ I A x) := by
  constructor
  · rw [fly_mix,hs.mix,H.norm,hs.flip A.v,aim_orth H K,aim_norm H K hs]
    linear_combination wave_sq (δ*freq M I A.t) x
  · intro i hi
    rw [fly_mix,act_mix,H.active i hi,aim_active H K hi,fly_t,rot]
    ring
  · intro i hi
    rw [fly_d,H.zero i hi,aim_active H K hi,shift]
    ring
  intro i
  rw [fly_mix,act_mix,fly_t,fly_d,shift,rot]
  linear_combination C (δ*freq M I A.t) x*H.diff i

end PL01.Family.Coin.Fixed.Core.Saddle
