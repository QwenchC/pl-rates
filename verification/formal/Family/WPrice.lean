import Family.WFace
/-! From an exact noiseless arc to a lower support for the noisy factor. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
lemma restore_energy (H : Interior p ℓ) (ha : Shift α) (z : ℝ) :
    restore α (energyAt (param (ha.inside H)) z)=energyAt (param H) z := by
  have hu := (param H).ha
  have ht : energyAt (param (ha.inside H)) z=tilt α (energyAt (param H) z) := by
    have hd := ha.den (Schedule.energyAt_lt (param H) z).le
    rw [energyAt,ha.scaled_a H,tilt,eq_div_iff hd.ne',energyAt]
    have := ha.gap
    field_simp
    ring
  rw [ht,restore_tilt ha (Schedule.energyAt_lt (param H) z).le]

theorem shifted_face (H : Interior p ℓ) (ha : Shift α)
    (A : Pattern (param (ha.inside H)) (adjusted α h-1) r) :
    ∃ (F : Smooth Plane) (x y : Plane),
      Touch F p ℓ h (α*r) r (cos A.sumAng) (energyAt (param H) A.z) x y := by
  have J := face A
  rw [param_p,param_lower,add_sub_cancel] at J
  have K := J.pull H.valid ha
  rwa [restore_energy H ha] at K

def HasFloor (p ℓ h e : ℝ) :=
  ∃ r C η, factorSq p ℓ h e=r^2 ∧ Floor p ℓ h (h*e) r C η

theorem tilted_floor (H : Interior p ℓ) (hh : 1<h) (he : 0≤e) (ha : Shift α)
    (hw : weighted p ℓ h α=(h*e)^2)
    (hd : adjusted α h-1<boundary (param (ha.inside H))) : HasFloor p ℓ h e := by
  have ht := ha.hgt hh
  obtain ⟨A⟩ := middle_pattern (param (ha.inside H)) (sub_pos.mpr ht) hd
  let r := factor (param (ha.inside H)) (1+(adjusted α h-1))
  have hr : price p ℓ h α=r^2 := by
    rw [price,rate_interior (ha.inside H) (zero_lt_one.trans ht)]
    unfold r
    rw [add_sub_cancel]
  have heq := ha.amplitude hh he hw A.rpos.le hr
  obtain ⟨F,x,y,J⟩ := shifted_face H ha A
  rw [heq] at J
  exact ⟨r,_,_,(ha.solves H.valid he hw).trans hr,
    J.floor H.valid ⟨neg_one_le_cos _,cos_le_one _⟩⟩

end Relative
end PL01.Family
