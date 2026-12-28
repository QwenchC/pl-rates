import Papers.ContactJet
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}
variable {d e j : ℝ} {N : ℝ → Node}
namespace Jet
variable (H : Jet p ℓ N t d e j)
include H

lemma vert (hl : ℓ<1) :
    HasDerivAt (fun u => (N u).U ℓ) ((1-p*Fan.theta (N t).a ((N t).r ℓ))*d) t := by
  by_cases he : ℓ=0
  · subst ℓ
    simp only [Node.U,Node.r,V,n,zero_mul,sub_zero,Real.sqrt_one,Fan.theta]
    have h := H.bal
    simp only [n,zero_mul,sub_zero,one_mul] at h
    convert! H.dy.sub (((H.da.pow 2).div_const (1+1)).mul H.dw) using 1
    simp only [Pi.pow_apply]
    linear_combination (N t).a*h
  have hg : ∀ᶠ u in 𝓝 t, |(N u).a|<1 :=
    H.da.continuousAt.abs.eventually (gt_mem_nhds H.small)
  have hm := ((H.mass hl).sub H.along).div_const ℓ
  have heq : ((1-p*Fan.theta (N t).a ((N t).r ℓ))*d)=
      (p*(N t).r ℓ*d-(p-ℓ)*d)/ℓ := by
    rw [eq_div_iff he]
    have hh : ℓ*Fan.theta (N t).a ((N t).r ℓ)=1-(N t).r ℓ :=
      Fan.theta_cancel (vp hl H.small) (vs hl H.small)
    linear_combination -p*d*hh
  rw [heq]
  apply hm.congr_of_eventuallyEq
  filter_upwards [hg] with u hu
  rw [eq_div_iff he]
  have hh : ℓ*Fan.theta (N u).a ((N u).r ℓ)=1-(N u).r ℓ :=
    Fan.theta_cancel (vp hl hu) (vs hl hu)
  simp only [Node.U,Node.W,Pi.sub_apply]
  linear_combination -(N u).w*hh

lemma fee (hp : 0<p) (hk : 0<k) (he : (1-p)*k^2=p-ℓ) :
    HasDerivAt (fun u => (N u).fee p ℓ k) ((1-p)*(N t).proj*d) t := by
  have h1 := ((H.dx.pow 2).add (((H.dy.div_const k).pow 2).const_mul ℓ)).div_const 2
  have h2 := (H.horiz.mul H.dx).add ((H.along.div_const k).mul (H.dy.div_const k))
  have h3 := ((H.pair.pow 2).add ((H.dw.div_const k).pow 2)).div_const (2*p)
  convert! (h1.add h2).sub h3 using 1
  simp only [Node.proj,Node.Z]
  field_simp
  linear_combination (norm := skip) (2*p*d*(N t).y + 2*(N t).w*(N t).a*e)*he
  ring_nf
  field_simp
  ring
end Jet
end PL01.Family.PG.Transfer
