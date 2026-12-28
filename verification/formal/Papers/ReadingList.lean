import Papers.EnergyEquality
import Papers.ScheduleCases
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

def walk (g : E → E) (e : ℝ) (x y : E) : List ℝ → Prop
  | [] => x=y
  | h::L => ∃ z,Step g h e x z ∧ walk g e z y L

def prod (p ℓ e : ℝ) (l : List ℝ) := (l.map (fun h => factorSq p ℓ h e)).prod

def scores (p ℓ e : ℝ) (l : List ℝ) : Set ℝ :=
  {r | ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : CompleteSpace V) (F : Smooth V) (x y : V),
      Admissible F p ℓ ∧ 0<F.f x ∧ walk F.g e x y l ∧ r=F.f y/F.f x}

def worst (p ℓ e : ℝ) (l : List ℝ) := sSup (scores.{0} p ℓ e l)

@[simp] lemma prod_nil : prod p ℓ e []=1 := rfl
@[simp] lemma prod_cons : prod p ℓ e (h::l)=factorSq p ℓ h e*prod p ℓ e l := rfl

lemma prod_pos (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (l : List ℝ) :
    0<prod p ℓ e l := by
  induction l with
  | nil => exact zero_lt_one
  | cons h l ih => exact mul_pos (rate_pos H he he' h) ih

section
variable (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
include H he he'

lemma bound (U : Admissible F p ℓ) (W : walk F.g e x y l) :
    F.f y≤prod p ℓ e l*F.f x := by
  induction l generalizing x with
  | nil =>
    rw [walk] at W
    rw [prod_nil,one_mul,W]
  | cons h l ih =>
    obtain ⟨z,A,B⟩ := W
    rw [prod_cons,mul_comm (factorSq ..),mul_assoc]
    exact (ih B).trans (mul_le_mul_of_nonneg_left
      ((sharp H.valid he h).1 F U.pl U.lower U.nn _ _ A) (prod_pos H he he' l).le)

lemma bounded (l : List ℝ) : prod p ℓ e l∈upperBounds (scores.{u} p ℓ e l) := by
  rintro _ ⟨_,_,_,_,_,_,_,U,hx,W,rfl⟩
  exact (div_le_iff₀ hx).mpr (bound H he he' U W)

lemma pull (U : Admissible F p ℓ) (hx : 0<F.f x) (W : walk F.g e x y l)
    (A : F.f y=prod p ℓ e l*F.f x) (hk : k∈l) (hn : k≠0) :
    ∃ η, Mark H e k η ∧ ‖F.g x‖^2=2*η*F.f x := by
  induction l generalizing x with
  | nil => simp at hk
  | cons h l ih =>
    obtain ⟨z,B,T⟩ := W
    have hz := (sharp H.valid he h).1 F U.pl U.lower U.nn _ _ B
    have hv := bound H he he' U T
    rw [prod_cons,mul_comm (factorSq ..),mul_assoc] at A
    have hp := prod_pos H he he' l
    have hu := le_antisymm hz (le_of_mul_le_mul_left (A.ge.trans hv) hp)
    have hz0 := (mul_pos (rate_pos H he he' h) hx).trans_eq hu.symm
    rw [← hu] at A
    rcases eq_or_ne h 0 with heq|heq
    · subst h
      have h0 : k∈l := (List.mem_cons.mp hk).resolve_left hn
      have hh : z=x := by simpa [Step,sub_eq_zero] using B
      subst z
      exact ih hx T A h0
    obtain ⟨η,M,hh,hz'⟩ := equality H he he' U hx heq B hu
    rcases List.mem_cons.mp hk with hk|hk
    · exact ⟨η,hk.symm ▸ M,hh⟩
    obtain ⟨θ,N,hq⟩ := ih hz0 T A hk
    have ht : η=θ := mul_left_cancel₀ (by norm_num : (2:ℝ)≠0)
      (mul_right_cancel₀ hz0.ne' (hz'.symm.trans hq))
    exact ⟨θ,N,ht ▸ hh⟩
end

end Lists

end Relative.Saturated
end PL01.Family
