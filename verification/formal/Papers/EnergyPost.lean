import Papers.EnergyBand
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

lemma tiny (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (hh : 0<h) (hs : h≤1) :
    ∃ a, Shift a ∧ weighted p ℓ h a=(h*e)^2 ∧ adjusted a h∈Ioc 0 1 := by
  rcases he.eq_or_lt with he|he
  · subst e
    exact ⟨0,⟨le_rfl,zero_lt_one⟩,by simp [weighted],by simpa [adjusted] using And.intro hh hs⟩
  obtain ⟨a,C,hw,hq⟩ := short_price H.valid H.hp' hh hs he he'
  let r := 1-h*(1-e)*p
  have h1 : 0<1-h*p := sub_pos.mpr ((mul_le_of_le_one_left H.hp.le hs).trans_lt H.hp')
  have h2 : e<r := by
    unfold r
    linarith only [mul_pos (sub_pos.mpr he') h1]
  have h3 : a*r=h*e := by
    apply (sq_eq_sq₀ (mul_pos C.pos (he.trans h2)).le (mul_pos hh he).le).mp
    rw [mul_pow]
    exact (congrArg (a^2*·) hq.symm).trans hw
  have h4 := lt_of_mul_lt_mul_right (h3.trans_lt (mul_lt_mul_of_pos_left h2 hh))
    (he.trans h2).le
  exact ⟨a,⟨C.pos.le,C.lt⟩,hw,div_pos (sub_pos.mpr h4) C.gap,
    (div_le_one C.gap).mpr (by linarith only [hs])⟩

lemma precritical (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (hh : 1<h)
    (hc : offset p ℓ e h ≤ critical (familyAt H e h) 0) :
    h≤ steps H e 0 := by
  have hs := (stop_iff _ he he' hh.le).mpr
    ((gap_eq H he he' hh).mpr (hc.trans_lt (critical_lt _ le_rfl)))
  by_contra! hv
  obtain ⟨z,hz,ht⟩ := invert_steps H he he' ⟨hv.le,hs⟩
  have hp : 0<z := lt_of_le_of_ne hz (by intro h0;rw [← h0] at ht;exact hv.ne ht)
  have hx := (site H he he' hz).span
  rw [ht] at hx
  exact ((critical_mono (familyAt H e h)) (le_refl (0:ℝ)) hz hp).not_ge (hx.ge.trans hc)

lemma shifted_mark (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (hh : 1<h) :
    ∃ η, Mark H e h η ∧ η≤1 ∧
      Schedule.energy (familyAt H e h) (adjusted (delay p ℓ e h) h)=tilt (delay p ℓ e h) η := by
  let K := familyAt H e h
  let a := delay p ℓ e h
  have ha : Shift a := delay_shift H he he' hh.le
  have hp := ha.hgt hh
  rcases Schedule.casesOf K (zero_lt_one.trans hp).ne' with L|L|⟨z,hz,hq⟩
  · refine ⟨p,.inl ⟨⟨zero_lt_one.trans hh,precritical H he he' hh ?_⟩,rfl⟩,H.hp'.le,?_⟩
    · change adjusted a h-1 ≤ critical K 0
      linarith only [L.2]
    rw [L.energy_eq,show K=param (ha.inside H) from familyAt_eq H ha,param_p]
  · have hb : 1+boundary K ≤ adjusted a h := L.resolve_left (zero_lt_one.trans hp).not_gt
    have ht : stop (param H) e ≤ h := by
      by_contra! hu
      have hx := (gap_eq H he he' hh).mp ((stop_iff _ he he' hh.le).mp hu)
      change adjusted a h-1 < boundary K at hx
      linarith only [hx,hb]
    refine ⟨1,.inr (.inl ⟨.inr ht,rfl⟩),le_rfl,?_⟩
    rw [L.energy_eq,tilt,mul_one,mul_one,div_self ha.gap.ne']
  have S : Direct.Site H e z h := ⟨hz.le,hh,by
    change adjusted a h-1=critical K z
    linarith only [hq]⟩
  refine ⟨energyAt (param H) z,.inr (.inr ⟨z,hz,S.only he he' (site H he he' hz.le),rfl⟩),
    (Schedule.energyAt_lt ..).le,?_⟩
  rw [hq,Schedule.critical_energy _ hz,familyAt_eq H ha]
  have hd := ha.den (Schedule.energyAt_lt (param H) z).le
  rw [energyAt,ha.scaled_a H,tilt,eq_div_iff hd.ne',energyAt]
  have := (param H).ha
  have := ha.gap
  field_simp
  ring

end Relative.Saturated
end PL01.Family
