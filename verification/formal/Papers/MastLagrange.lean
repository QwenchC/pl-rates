import Papers.MastRoot
import Papers.MastProgram
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

def affinePrice (R : Device N k) (B : Slot N) (δ : ℝ) (x : Directions N) :=
  quoteAt R (δ,issue k B) (profile B k x)

lemma price_cda (R : Device N k) (B : Slot N) (δ : ℝ) :
    ContDiffAt ℝ ω (affinePrice R B δ) 0 :=
  (quoteAt R (δ,issue k B)).contDiff.comp_contDiffAt _ (profile_cda B k)

structure AtPoint (R : Device N k) (B : Slot N) (δ : ℝ) (A : Jet (Ix N)) : Prop where
  inside : k<N
  sat : Point k δ B A
  fit : R.row (arrange (δ,issue k B))=A
  good : GoodAt R δ (issue k B)

namespace AtPoint
variable {R : Device N k}
variable (K : AtPoint R B δ A)
include K

lemma lc : HasFDerivAt (fun x => affinePrice R B δ x-barrier B R δ x)
    (0 : Directions N →L[ℝ] ℝ) 0 := by
  have h : GoodAt R δ (profile B k 0) := by rw [profile_zero];exact K.good
  have hc := h.contact (P:=profile B k) ((profile_cda B k).differentiableAt (by simp))
    (Eventually.of_forall (clean_profile B k))
  rw [profile_zero] at hc
  exact hc

lemma norm : barrier B R δ 0=A.t^2/2 := by
  rw [barrier,profile_zero,height,K.fit]
lemma warm : startE B k δ 0=A.t^2/2 := by
  change startE B k δ (0,0)=_
  rw [startE,shiftD_zero,shiftM_zero,K.sat.height]

lemma expansion (x : Directions N) :
    expense B x-earn B*(1-startE B k δ x+affinePrice R B δ x) =
    remainder k δ B A (shiftD B x) (shiftM B x) := by
  rw [expense,startE,affinePrice,priced_at,K.fit,profile,remainder,tariff,earn]
  simp only [panel]
  ring

lemma frozen_derivative :
    HasFDerivAt (fun x => expense B x-earn B*(1-startE B k δ x+affinePrice R B δ x))
      (0 : Directions N →L[ℝ] ℝ) 0 := by
  have ht := (startE_cda B k δ).differentiableAt (by simp)
  have hc := (price_cda R B δ).differentiableAt (by simp)
  have h := (expense_cda B (by have := K.inside;omega)).differentiableAt (by simp)
  apply tangent_zero_axes (by fun_prop)
  · intro M
    rw [K.expansion,shiftD_zero]
    exact K.sat.remainder_zero K.inside.le (shift_symm B (M,0))
  intro D
  rw [K.expansion,shiftM_zero,remainder,K.sat.free_table K.inside,sub_self]

lemma energy_derivative :
    HasFDerivAt (fun x => expense B x+earn B*(startE B k δ x-barrier B R δ x))
      (0 : Directions N →L[ℝ] ℝ) 0 := by
  have h := (K.frozen_derivative.add_const (earn B)).add (K.lc.const_smul (earn B))
  simp only [smul_zero,add_zero] at h
  apply h.congr_of_eventuallyEq
  refine Eventually.of_forall fun x => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma normalized_derivative :
    HasFDerivAt (fun x => expense B x+(√2*A.t*earn B)*testF B R δ x)
      (0 : Directions N →L[ℝ] ℝ) 0 := by
  have h : DifferentiableAt ℝ (barrier B R δ) 0 := by
    have hc := (price_cda R B δ).differentiableAt (by simp)
    have he : (fun x => affinePrice R B δ x-barrier B R δ x)=affinePrice R B δ-barrier B R δ := rfl
    have hd := K.lc.differentiableAt
    rw [he] at hd
    simpa only [sub_sub_cancel] using hc.sub hd
  exact root_transfer ((startE_cda B k δ).differentiableAt (by simp)) h K.sat.price.tp
    K.warm K.norm K.energy_derivative

lemma active : testF B R δ 0=0 := by rw [testF,K.warm,K.norm,sub_self,zero_div]
end AtPoint

end PL01.Family.Coin.Fixed.Core.Star
