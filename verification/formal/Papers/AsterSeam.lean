import Papers.AsterCost
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

def glue {α : Type*} (b : ℝ) (f g : ℝ → α) (t : ℝ) := if t≤b then f t else g t
lemma glue_l {α : Type*} (f g : ℝ → α) (ht : t≤b) : glue b f g t=f t := ite_eq_left ht
lemma glue_r {α : Type*} {f g : ℝ → α} (he : f b=g b) (ht : b≤ t) :
    glue b f g t=g t := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,glue_l _ _ le_rfl,he]
  exact ite_eq_right h.not_ge
lemma glue_cont (ha : a≤b) (hc : b≤c) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc b c)) (he : f b=g b) :
    ContinuousOn (glue b f g) (Icc a c) := by
  rw [← Icc_union_Icc_eq_Icc ha hc]
  exact (hf.congr (fun _ ht => glue_l _ _ ht.2)).union_of_isClosed
    (hg.congr (fun _ ht => glue_r he ht.1)) isClosed_Icc isClosed_Icc

lemma glue_mono (ha : a≤b) (hc : b≤c) (hf : MonotoneOn f (Icc a b))
    (hg : MonotoneOn g (Icc b c)) (he : f b=g b) :
    MonotoneOn (glue b f g) (Icc a c) := by
  intro u hu v hv huv
  rcases le_total v b with h|h
  · rw [glue_l _ _ h,glue_l _ _ (huv.trans h)]
    exact hf ⟨hu.1,huv.trans h⟩ ⟨hv.1,h⟩ huv
  rw [glue_r he h]
  rcases le_total u b with h'|h'
  · rw [glue_l _ _ h']
    exact ((hf ⟨hu.1,h'⟩ ⟨ha,le_rfl⟩ h').trans_eq he).trans
      (hg ⟨le_rfl,hc⟩ ⟨h,hv.2⟩ h)
  rw [glue_r he h']
  exact hg ⟨h',hu.2⟩ ⟨h,hv.2⟩ huv

structure Seam (a b c : ℝ) (W W' : ℝ → Vec) (Ω Ω' : ℝ → ℝ) : Prop where
  lhs : Sheet a b W Ω
  rhs : Sheet b c W' Ω'
  eqw : W b=W' b
  eqo : Ω b=Ω' b

namespace Seam
variable (E : Seam a b c W W' Ω Ω')
include E
lemma both : Sheet a c (glue b W W') (glue b Ω Ω') := by
  have hl := E.lhs.sorted
  have hr := E.rhs.sorted
  have h (i : Fin 3) : (fun t => glue b W W' t i)=glue b (fun t => W t i) (fun t => W' t i) := by
    funext t
    simp only [glue]
    split <;> rfl
  refine ⟨hl.trans hr,?_,glue_cont hl hr E.lhs.co E.rhs.co E.eqo,?_,?_⟩
  · intro i
    rw [h i]
    exact glue_cont hl hr (E.lhs.cw i) (E.rhs.cw i) (congrFun E.eqw i)
  · intro i
    rw [h i]
    exact glue_mono hl hr (E.lhs.mw i) (E.rhs.mw i) (congrFun E.eqw i)
  intro t ht
  rcases le_total t b with h|h
  · rw [glue_l _ _ h]
    exact E.lhs.po _ ⟨ht.1,h⟩
  rw [glue_r E.eqo h]
  exact E.rhs.po _ ⟨h,ht.2⟩
end Seam

end PL01.Family.TwoQuery.Pattern
