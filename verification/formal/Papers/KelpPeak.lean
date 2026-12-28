import Papers.KelpClamp
import Papers.KelpPermit
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

lemma bill_compare (hz : 0<z) (hb : 0<b) (hβ : 0<β) (_ht : β≤lengthT z t) :
    bill z b (reach b β)≤gap b (lengthT z t) β := by
  rcases le_total β (1/z) with h|h
  · have hz' := one_div_pos.mpr hz
    have he := bill_as_gap hb hz' ⟨hβ.le,h⟩
    rw [one_div_one_div] at he
    exact he.trans_le (gap_mono hb hβ.le hz' h (lengthT_ge hz t))
  rw [bill_zero hz hb ⟨(reach_pos hb _).le,reach_anti hb (one_div_pos.mpr hz).le h⟩]
  exact gap_pos hb (lengthT_pos hz _) hβ

lemma Free.raise (F : Free x y z k V W)
    (hα : 0<α)
    (h : pointFee x α k s≤A) :
    (1-x)*bill (1/k) 1 (reach 1 α)≤A := by
  rw [bill_first F.steep hα.le]
  split
  next he => exact (fee_mono F.small hα.le F.steep he (cornerLength_ge _ _)).trans h
  exact (fee_pos F.small hα (cornerLength_pos F.steep s)).trans h

lemma Free.ready (F : Free x y z k V b) (hR : R=reach 1 α) (hα : 0<α)
    (hc : bill z b R≤B)
    (hn : (α≤k → f₀ x k α≤A) ∧ (k<α → 0≤A)) :
    Affordable x y z R A B := by
  subst R
  have ht := F.first (R:=reach 1 α) ⟨(reach_pos one_pos _).le,reach_le one_pos _⟩
  rw [bill_first F.steep hα.le] at ht
  split at ht
  next h => exact ⟨_,_,_,ht,hn.1 h,hc⟩
  next h => exact ⟨_,_,_,ht,hn.2 (lt_of_not_ge h),hc⟩

end PL01.Family.TwoQuery.Pattern
