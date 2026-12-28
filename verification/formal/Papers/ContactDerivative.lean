import Family.Peak
import PL01.Stationary
/-! Equality in a lower support forces an eigenvector at the base point. -/
open Real Set Filter
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {κ : Param} {F : Smooth E} {x y v : E} {H : E →L[ℝ] E} {p h ℓ z r d : ℝ}

lemma support_derivative (hs : Strong F ℓ) (hv : F.g (x+v)=F.g x+ℓ • v)
    (hH : HasFDerivAt F.g H x) : H v = ℓ • v := by
  let w := x+v
  have h1 := hs x w
  have h2 := hs w x
  rw [show F.g w = F.g x+ℓ • v from hv,show x-w = -v by unfold w; abel,
    norm_neg,inner_neg_right,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h2
  have hw : w-x=v := add_sub_cancel_left _ _
  rw [hw] at h1
  suffices ∀ u : E, ⟪H v,u⟫ = ⟪ℓ • v,u⟫ from
    ext_inner_right ℝ this
  intro u
  let P := fun t : ℝ => x+t • u
  have h0 : P 0 = x := by simp [P]
  have hp : HasDerivAt P u 0 := deriv_line x u
  have ht := hp.const_sub w
  have hd := ((deriv_fun_line F x u).add ((deriv_grad_line hH u).inner ℝ ht)).add
    (ht.norm_sq.const_mul (ℓ/2))
  have hm : IsLocalMax (fun t => F.f (P t)+⟪F.g (P t),w-P t⟫+ℓ/2*‖w-P t‖^2) 0 := by
    filter_upwards with t
    rw [h0,hw]
    exact (hs (P t) w).trans (by linarith only [h1,h2])
  have he := hm.hasDerivAt_eq_zero hd
  simp only [P,zero_smul,add_zero,hw,inner_neg_right,Smooth.symm hH u v] at he
  rw [real_inner_smul_left]
  linarith only [he]

lemma Peak.edge_end (A : Peak κ z F x y) :
    let v := -(critical κ z • F.g x) - F.g y
    F.g (x+κ.n • v)= F.g x+κ.lower • (κ.n • v) := by
  intro v
  let b := link κ (critical κ z) (F.g x) (F.g y)
  have h := (canonical κ A.interior.le).stability A.interior A.pl A.lower A.nonneg x
    (right_mem_Icc.mpr zero_le_one)
  change ‖F.g (step F (1+critical κ z) x+1 • link κ (critical κ z) (F.g x) (F.g (step F (1+critical κ z) x)))-
    F.g (step F (1+critical κ z) x)-1 • link κ (critical κ z) (F.g x) (F.g (step F (1+critical κ z) x))‖^2 ≤
    _*((rho κ z)^2*F.f x-F.f (step F (1+critical κ z) x)) at h
  rw [← A.move,one_smul,A.hit,sub_self,mul_zero] at h
  have he : F.g (y+b)-F.g y-b=0 := norm_eq_zero.mp (by nlinarith only [h])
  have hb : y+b=x+κ.n • v := by
    have hu := A.move
    unfold step at hu
    unfold b link k v Param.n
    rw [hu]
    module
  rw [← hb,sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he),smul_smul,
    show κ.lower*κ.n = -κ.m from div_mul_cancel₀ _ κ.npos.ne']
  unfold b link k v Param.n
  module

lemma Peak.eigen (A : Peak κ z F x y) (hH : HasFDerivAt F.g H x) :
    H (endpoint F x (critical κ z))=κ.lower • endpoint F x (critical κ z) := by
  have he := support_derivative A.lower A.edge_end hH
  rw [map_smul,smul_comm κ.lower] at he
  rw [endpoint,← A.move]
  exact smul_right_injective E κ.npos.ne' he

end PL01.Family
