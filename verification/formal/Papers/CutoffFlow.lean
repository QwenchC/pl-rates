import Papers.CutoffBounds
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}


namespace Orbit
variable {U : Orbit p ℓ z S F}
def level (ℓ : ℝ) (S : ℝ → ℝ) (t : ℝ) := R ℓ t*S t
def rate (ℓ : ℝ) (S F : ℝ → ℝ) (t : ℝ) := gamma ℓ t*P ℓ S F t
structure Profile (U : Orbit p ℓ z S F) : Prop where
  pay : 0≤P ℓ S F (-z)
  bound : 3/5≤gamma ℓ z

namespace Profile
variable (D : Profile U)
include D
lemma nn (ht : t∈Icc (-z) z) : 0≤P ℓ S F t := D.pay.trans (U.end_P ht)

omit D in
include U in
lemma lower (ha : a∈Icc (-z) z) (hb : b∈Icc (-z) z) (hab : a≤b)
    (h : ∀ t∈Icc a b,x ≤ rate ℓ S F t) :
    (b-a)*x≤level ℓ S b-level ℓ S a := by
  have e := compare_derivs hab (f:=fun t => t*x) (f':=fun _ => x)
    (g:=level ℓ S) (g':=rate ℓ S F)
    (fun t _ => by simpa using! (hasDerivAt_id' t).mul_const x)
    (fun _ ht => U.rsd (U.inside_arc (Icc_subset_Icc ha.1 hb.2 ht))) h
  rw [sub_mul];exact e
omit D in
include U in
lemma upper (ha : a∈Icc (-z) z) (hb : b∈Icc (-z) z) (hab : a≤b)
    (h : ∀ t∈Icc a b,rate ℓ S F t≤x) :
    level ℓ S b-level ℓ S a≤(b-a)*x := by
  have e := compare_derivs hab (g:=fun t => t*x) (g':=fun _ => x)
    (f:=level ℓ S) (f':=rate ℓ S F)
    (fun _ ht => U.rsd (U.inside_arc (Icc_subset_Icc ha.1 hb.2 ht)))
    (fun t _ => by simpa using! (hasDerivAt_id' t).mul_const x) h
  rw [sub_mul];exact e

lemma earlier (ht : t∈Icc (-z) z) :
    level ℓ S t-level ℓ S (-z)≤(t- -z)*P ℓ S F t := by
  apply upper (U:=U) (left_mem_Icc.mpr (neg_le_self U.hz.le)) ht ht.1
  intro x hx
  have he : x∈Icc (-z) z := ⟨hx.1,hx.2.trans ht.2⟩
  exact le_trans (mul_le_of_le_one_left (D.nn he) (Cutoff.gamma_le U.lt (U.inside_arc he)))
    (U.high he ht hx.2).2.2
lemma later (ht : t∈Icc (-z) z) :
    (z-t)*(3/5*P ℓ S F t)≤level ℓ S z-level ℓ S t := by
  apply lower (U:=U) ht (right_mem_Icc.mpr (neg_le_self U.hz.le)) ht.2
  intro x hx
  have he : x∈Icc (-z) z := ⟨ht.1.trans hx.1,hx.2⟩
  exact mul_le_mul (D.bound.trans (Orbit.gamma_min U.lt U.ht he)) (U.high ht he hx.1).2.2
    (D.nn ht) (gp U.lt (U.inside_arc he)).le

lemma gain (ht : t∈Icc (-z) z) :
    (t+z)*(gamma ℓ z*P ℓ S F (-z))≤level ℓ S t-level ℓ S (-z) := by
  rw [← sub_neg_eq_add]
  apply lower (U:=U) (left_mem_Icc.mpr (neg_le_self U.hz.le)) ht ht.1
  intro x hx
  have he : x∈Icc (-z) z := ⟨hx.1,hx.2.trans ht.2⟩
  exact mul_le_mul (Orbit.gamma_min U.lt U.ht he) (U.end_P he) D.pay (gp U.lt (U.inside_arc he)).le
end Profile
end Orbit
end PL01.Family.PG.Transfer
