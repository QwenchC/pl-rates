import Papers.ExactRead
import Papers.RegularLimits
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

lemma exact_energy (H : Interior p ℓ) (hh : 0<h) (U : Admissible F p ℓ)
    (hx : 0<F.f x) (hy : y=step F h x)
    (he : F.f y=rate p ℓ h*F.f x) :
    ‖F.g x‖^2=2*Schedule.energy (param H) h*F.f x ∧
    ‖F.g y‖^2=2*Schedule.energy (param H) h*F.f y := by
  apply Schedule.tight_energy _ _ U.nn hx hh.ne' hy
  · rw [Schedule.gain,ite_eq_right hh.not_ge,← rate_interior H hh]
    exact he
  · rw [param_p]
    exact U.pl
  rw [param_lower]
  exact U.lower

namespace Transfer
variable (T : Transfer F G α p ℓ h x y) (H : Interior p ℓ) (ha : Shift α)
include T ha

lemma back_energy (u : E)
    (he : ‖G.g (up F α u)‖^2=2*tilt α η*G.f (up F α u)) (hu : η≤1) :
    ‖F.g u‖^2=2*η*F.f u := by
  have hp := ha.gap
  have hd := ha.den hu
  rw [T.grad,T.val,norm_smul,Real.norm_eq_abs,abs_of_pos hp,tilt] at he
  field_simp at he
  linear_combination he

lemma both (hh : 0<adjusted α h) (hu : η≤1)
    (he : Schedule.energy (param (ha.inside H)) (adjusted α h)=tilt α η) :
    ‖F.g x‖^2=2*η*F.f x ∧ ‖F.g y‖^2=2*η*F.f y := by
  have K := exact_energy (ha.inside H) hh T.ad T.start T.land T.hit
  rw [he] at K
  exact ⟨T.back_energy ha _ K.1 hu,T.back_energy ha _ K.2 hu⟩

lemma irregular (hh : 1<h)
    (hs : adjusted α h-1<boundary (param (ha.inside H))) :
    ¬DifferentiableAt ℝ F.g x := by
  intro hd
  have K := T.hit
  rw [T.land] at K
  exact PL01.Family.irregular (ha.inside H) (ha.hgt hh) (by linarith only [hs])
    T.ad.pl T.ad.lower T.ad.nn T.start K (T.diff hd)
end Transfer

theorem strict_nondiff (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
    (hh : h∈Ioo 1 (stop (param H) e)) (U : Admissible F p ℓ)
    (hx : 0<F.f x) (hs : Step F.g h e x y)
    (hy : F.f y=factorSq p ℓ h e*F.f x) : ¬DifferentiableAt ℝ F.g x := by
  have ha := delay_shift H he he' hh.1.le
  obtain ⟨G,T⟩ := lift H.valid ha he U hx (delay_works H he he' hh.1) hs hy
  have ht := (gap_eq H he he' hh.1).mp ((stop_iff _ he he' hh.1.le).mp hh.2)
  rw [familyAt_eq H ha] at ht
  exact T.irregular H ha hh.1 ht

end Relative.Saturated
end PL01.Family
