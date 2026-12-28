import Papers.CutoffFlow
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

namespace Orbit
variable {U : Orbit p ℓ z S F}

namespace Profile
variable (D : Profile U)
include D

omit D in
lemma neg_mem (ht : t∈Icc (-z) z) : -t∈Icc (-z) z :=
  ⟨neg_le_neg ht.2,by linarith only [ht.1]⟩

omit D in
include U in
lemma reflect (ht : t∈Icc (-z) z) (hh : t≤0) :
    level ℓ S t-level ℓ S (-z)≤level ℓ S z-level ℓ S (-t) := by
  have h (a : ℝ) (ha : a∈Icc (-z) t) :
      HasDerivAt (fun x => -(level ℓ S x+level ℓ S (-x)))
        (gamma ℓ a*(P ℓ S F (-a)-P ℓ S F a)) a := by
    have he : a∈Icc (-z) z := ⟨ha.1,ha.2.trans ht.2⟩
    have h1 := U.rsd (U.inside_arc he)
    have h2 := (U.rsd (U.inside_arc (neg_mem he))).comp a (hasDerivAt_neg a)
    convert! (h1.add h2).neg using 1
    rw [show gamma ℓ (-a)=gamma ℓ a by rw [gamma,w_even,v_even,gamma]]
    ring
  have e := increase ht.1 (fun a ha => (h a ha).continuousAt.continuousWithinAt)
    (fun a ha => by
      have he : a∈Icc (-z) z := ⟨ha.1.le,ha.2.le.trans ht.2⟩
      exact ⟨_,h _ (Ioo_subset_Icc_self ha),mul_nonneg
        (gp U.lt (U.inside_arc he)).le (sub_nonneg.mpr (U.high he (neg_mem he)
          (le_neg_self_iff.mpr (ha.2.le.trans hh))).2.2)⟩)
  simp only [neg_neg] at e
  linarith only [e]

lemma flank (ht : t∈Icc (-z) z) (hh : t≤0) :
    level ℓ S t-level ℓ S (-z)≤(t- -z)*rate ℓ S F t := by
  apply upper (U:=U) (left_mem_Icc.mpr (neg_le_self U.hz.le)) ht ht.1
  intro x hx
  have h : x∈Icc (-z) z := ⟨hx.1,hx.2.trans ht.2⟩
  have h1 : t∈Icc (-(-x)) (-x) := ⟨by simpa using hx.2,by linarith only [hh,hx.2]⟩
  have hg := gamma_min U.lt (show -x<1 by linarith only [h.1,U.ht]) h1
  rw [show gamma ℓ (-x)=gamma ℓ x by simp only [gamma,w_even,v_even]] at hg
  exact mul_le_mul hg (U.high h ht hx.2).2.2 (D.nn h) (gp U.lt (U.inside_arc ht)).le
lemma center (ht : t∈Icc (-z) z) (hh : t≤0) :
    (-t-t)*rate ℓ S F t≤level ℓ S (-t)-level ℓ S t := by
  apply lower (U:=U) ht (neg_mem ht) (le_neg_self_iff.mpr hh)
  intro x hx
  have he := Icc_subset_Icc ht.1 (neg_mem ht).2 hx
  have hg := gamma_min U.lt (show -t<1 by linarith [ht.1,U.ht])
    (show x∈Icc (-(-t)) (-t) by simpa using hx)
  rw [show gamma ℓ (-t)=gamma ℓ t by simp only [gamma,w_even,v_even]] at hg
  exact mul_le_mul hg (U.high ht he hx.1).2.2 (D.nn ht) (gp U.lt (U.inside_arc he)).le
end Profile
end Orbit
end PL01.Family.PG.Transfer
