import Papers.KelpGradient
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

def Affordable (x y z R A B : ℝ) :=
  ∃ c d T, First x y z R c d T ∧ c≤A ∧ d≤B
def pointFee (x α k s : ℝ) := f₀ x (cornerLength k s) α
lemma fee_mono (hx : x≤1) (hα : 0≤α) (hh : 0<h) (hle : α≤h) (he : h≤l) :
    f₀ x h α≤f₀ x l α :=
  mul_le_mul_of_nonneg_left (gap_mono one_pos hα hh hle he) (sub_nonneg.mpr hx)
lemma fee_pos (hx : x≤1) (hα : 0<α) (hh : 0<h) : 0≤f₀ x h α :=
  mul_nonneg (sub_nonneg.mpr hx) (gap_pos one_pos hh hα)
lemma fee_empty (x α : ℝ) : f₀ x α α=0 := by simp [f₀]
lemma point_empty (x α k : ℝ) (he : cornerLength k s=α) : pointFee x α k s=0 := by
  rw [pointFee,he,fee_empty]

namespace Free
variable (F : Free x y z k V W)
include F

lemma width_match : W=Pattern.width k := F.joint.symm
lemma regular_fee (hs : s∈Icc (0:ℝ) (1/z)) (hα : α∈Icc (0:ℝ) (cornerLength k s)) :
    Affordable x y z (reach 1 α) (pointFee x α k s) (westFee z α k s) := by
  have E : West x y z k V W s (cornerLength k s) α (reach 1 α) :=
    ⟨F.toHub,F.side,F.width,hs.1,hs.2,cornerLength_pos F.steep _,cornerLength_sq k s,hα.1,hα.2,rfl⟩
  exact ⟨_,_,_,E.first,le_rfl,by rw [F.width_match];exact le_rfl⟩

lemma corrected (ht : s≤1/z) (hs : s<0 → α≤k) (ha : 0≤α) (hl : α≤cornerLength k s) :
    Affordable x y z (reach 1 α) (pointFee x α k s) (westFee z α k s) := by
  rcases le_or_gt 0 s with h|h
  · exact F.regular_fee ⟨h,ht⟩ ⟨ha,hl⟩
  have hh := F.regular_fee (left_mem_Icc.mpr (one_div_pos.mpr F.height).le)
    ⟨ha,(hs h).trans (cornerLength_ge _ _)⟩
  obtain ⟨m,n,T,hT,hm,hn⟩ := hh
  rw [pointFee,cornerLength_zero F.nn] at hm
  exact ⟨m,n,T,hT,hm.trans (fee_mono F.small ha F.steep (hs h) (cornerLength_ge _ _)),
    hn.trans (cost_falling F.height F.steep ⟨ha,hs h⟩ h.le)⟩

lemma shortened (hh : k≤α) :
    Affordable x y z (reach 1 α) 0 (bill z W (reach 1 α)) :=
  ⟨_,_,_,F.initial ⟨(reach_pos one_pos _).le,
    (reach_anti one_pos F.nn hh).trans_eq F.joint⟩,le_rfl,le_rfl⟩
end Free
lemma Affordable.relax (H : Affordable x y z R a b) (ha : a≤A) (hb : b≤B) :
    Affordable x y z R A B := by
  obtain ⟨m,n,T,hT,hm,hn⟩ := H
  exact ⟨m,n,T,hT,hm.trans ha,hn.trans hb⟩

end PL01.Family.TwoQuery.Pattern
