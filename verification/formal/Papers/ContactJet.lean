import Papers.ContactReadout
import Papers.ContactPeriod
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

structure Jet (p ℓ : ℝ) (N : ℝ → Node) (t d e j : ℝ) : Prop where
  small : |(N t).a|<1
  da : HasDerivAt (fun s => (N s).a) j t
  dx : HasDerivAt (fun s => (N s).x) ((N t).a*d+e) t
  dy : HasDerivAt (fun s => (N s).y) (d+(N t).a*e) t
  dw : HasDerivAt (fun s => (N s).w) (p*d+ℓ*(N t).a*e) t
  bal : j*(N t).w=n ℓ (N t).a*e

namespace Seed
variable (B : Seed p ℓ β L)

lemma arc_jet (h : t∈Icc (-B.z) B.z) :
    Jet p ℓ B.arc t (B.S t/w t) (B.F t/n ℓ t) 1 := by
  have ht := B.run.inside_arc h
  have hs := B.run.ds t ht
  have := wpos ht
  have hn := npos B.run.lt ht
  refine ⟨ht,hasDerivAt_id' t,?_,?_,?_,?_⟩
  · convert hs.const_add (-x0 L) using 1 <;> first | rfl | (simp only [arc];ring)
  · convert ((hasDerivAt_id' t).mul hs).const_add B.y0 using 1 <;> first | rfl | skip
    simp only [arc]
    field_simp
    unfold w
    ring
  · convert B.run.df t ht using 1 <;> first | rfl | (simp only [arc];ring)
  simp only [arc,one_mul,mul_div_cancel₀ _ hn.ne']

lemma bar_jet (t : ℝ) : Jet p ℓ B.bar t 1 0 0 := by
  refine ⟨B.run.right,hasDerivAt_const t B.z,?_,?_,?_,?_⟩
  · convert ((hasDerivAt_id' t).const_mul B.z).const_add (-x0 L+B.S B.z) using 1 <;> first | rfl | simp [bar]
  · simpa only [bar,mul_zero,add_zero] using
      (hasDerivAt_id' t).const_add (B.y0+B.z*B.S B.z)
  · convert ((hasDerivAt_id' t).const_mul p).const_add (B.F B.z) using 1 <;> first | rfl | simp [bar]
  simp
end Seed

variable {d e j : ℝ} {N : ℝ → Node}
namespace Jet
variable (H : Jet p ℓ N t d e j)
include H

lemma pair : HasDerivAt (fun u => (N u).a*(N u).w) (p*(N t).a*d+e) t := by
  convert H.da.mul H.dw using 1 <;> first | rfl | skip
  have h := H.bal
  unfold n at h
  linear_combination -h

lemma horiz : HasDerivAt (fun u => (N u).Z) (-(1-p)*(N t).a*d) t := by
  convert H.pair.sub H.dx using 1 <;> first | rfl | ring

lemma along : HasDerivAt (fun u => (N u).w-ℓ*(N u).y) ((p-ℓ)*d) t := by
  convert H.dw.sub (H.dy.const_mul ℓ) using 1 <;> first | rfl | ring

lemma mass (hl : ℓ<1) : HasDerivAt (fun u => (N u).W ℓ) (p*(N t).r ℓ*d) t := by
  have h := (dv hl H.small).comp t H.da
  convert H.dw.mul h using 1 <;> first | rfl | skip
  have := vp hl H.small
  simp only [Function.comp_apply,Node.r]
  field_simp
  rw [show V ℓ (N t).a^2=n ℓ (N t).a from vs hl H.small]
  linear_combination ℓ*(N t).a*H.bal
end Jet
end PL01.Family.PG.Transfer
