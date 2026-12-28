import Papers.ReadingHigh
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Saturated
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {F G : Smooth E} {x y : E}

namespace Lists
variable {l : List ℝ}

def Alternatives (H : Interior p ℓ) (e : ℝ) (l : List ℝ) :=
  (∀ h∈l,h≠0 → Low H e h) ∨ (∀ h∈l,h≠0 → High H e h) ∨
    ∃ h,∀ t∈l,t≠0 → h=t

variable (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
include he he'

lemma necessary (A : prod p ℓ e l∈scores.{u} p ℓ e l) :
    Alternatives H e l := by
  obtain ⟨V,_,_,_,G,u,v,U,hx,W,ht⟩ := A
  have eq := ((eq_div_iff hx.ne').mp ht).symm
  have pair (h k : ℝ) (hh : h∈l) (hk : k∈l) (hn : h≠0) (hm : k≠0) :
      (Low H e h ∧ Low H e k) ∨ (High H e h ∧ High H e k) ∨ h=k := by
    obtain ⟨η,M,ha⟩ := pull H he he' U hx W eq hh hn
    obtain ⟨θ,N,hb⟩ := pull H he he' U hx W eq hk hm
    have heq : η=θ := mul_left_cancel₀ (by norm_num : (2:ℝ)≠0)
      (mul_right_cancel₀ hx.ne' (ha.symm.trans hb))
    exact compatible H M (heq.symm ▸ N)
  by_cases L : ∀ h∈l,h≠0 → Low H e h
  · exact .inl L
  by_cases R : ∀ h∈l,h≠0 → High H e h
  · exact .inr (.inl R)
  push Not at L R
  obtain ⟨h,hh,hn,hL⟩ := L
  obtain ⟨k,hk,hm,hR⟩ := R
  have h1 := ((pair h k hh hk hn hm).resolve_left (fun q => hL q.1)).resolve_left
    (fun q => hR q.2)
  subst k
  exact .inr (.inr ⟨h,fun t ht hu =>
    ((pair h t hh ht hn hu).resolve_left (fun q => hL q.1)).resolve_left (fun q => hR q.1)⟩)

lemma sufficient (A : Alternatives H e l) : prod p ℓ e l∈scores.{0} p ℓ e l := by
  rcases A with L|R|⟨h,C⟩
  · exact short_case H he he' L
  · exact high_case H he he' R
  exact repeated H.valid he C

theorem criterion (l : List ℝ) : worst p ℓ e l=prod p ℓ e l ↔ Alternatives H e l := by
  have A := greatest H.valid he l
  refine ⟨fun h => necessary H he he' (h ▸ A.1),fun h => ?_⟩
  exact le_antisymm (bounded H he he' l A.1) (A.2 (sufficient H he he' h))

theorem schedule (l : List ℝ) :
    IsGreatest (scores.{0} p ℓ e l) (worst p ℓ e l) ∧
    (worst p ℓ e l=prod p ℓ e l ↔ Alternatives H e l) ∧
    (¬Alternatives H e l → worst p ℓ e l<prod p ℓ e l) :=
  ⟨greatest H.valid he l,criterion H he he' l,
    fun A => lt_of_le_of_ne (bounded H he he' l (greatest H.valid he l).1)
      fun h => A ((criterion H he he' l).mp h)⟩

end Lists

end Relative.Saturated
end PL01.Family
