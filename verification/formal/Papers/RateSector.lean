import Papers.SectorFormula
import Papers.BadRate
/-! A first-quadrant equation for the critical root. All arguments of arctangent are nonnegative. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q H : α → Prop} {x y : ℝ}
namespace Rates
variable {κ : Param} {d e c b t w a z r m : ℝ} {n : ℕ}

open Sector

lemma atan_gap (hx : 0≤x) (hy : x≤y) : Quarter (arctan y-arctan x) :=
  ⟨sub_nonneg.mpr (arctan_strictMono.monotone hy),
    (sub_le_self _ (arctan_nonneg.mpr hx)).trans (arctan_lt_pi_div_two y).le⟩

lemma sin_inj {a b : ℝ} (ha : Quarter a) (hb : Quarter b) (h : sin a=sin b) : a=b :=
  strictMonoOn_sin.injOn ⟨by linarith [ha.1,pi_pos],ha.2⟩ ⟨by linarith [hb.1,pi_pos],hb.2⟩ h

lemma arc_eq (ha : Quarter a) (hb : Quarter b) :
    Fold κ.K (sin a) (sin b) ↔ κ.K*a=b := by
  constructor
  · rintro ⟨t,ht,hs,h1,h2⟩
    rw [sin_inj ha ht h1,sin_inj hb hs h2]
  intro h
  exact ⟨_,ha,h.symm ▸ hb,rfl,by rw [h]⟩

def balance (κ : Param) (z v : ℝ) : Prop :=
  z<v ∧ z≤target κ z v ∧ Fold κ.K (sin (arctan (v/κ.K)-arctan (z/κ.K)))
    (sin (arctan (target κ z v)-arctan z))

lemma balance_root (κ : Param) (hz : 0≤z) : balance κ z (root κ z) := by
  have ht := tau_gt κ hz
  have hv := root_gt κ hz
  refine ⟨hv,ht.le,?_⟩
  apply (arc_eq (atan_gap (div_nonneg hz κ.Kpos.le) (div_le_div_of_nonneg_right hv.le κ.Kpos.le))
    (atan_gap hz ht.le)).mpr
  have he := root_angle κ hz
  rw [angle] at he
  exact eq_sub_of_add_eq' he

lemma balance_only (hm : κ.m≠0) (hz : 0≤z) (h : balance κ z t) : root κ z=t := by
  obtain ⟨hv,hl,h⟩ := h
  have he := (arc_eq (atan_gap (div_nonneg hz κ.Kpos.le)
    (div_le_div_of_nonneg_right hv.le κ.Kpos.le)) (atan_gap hz hl)).mp h
  exact (root_unique κ hz hv (by rw [Family.F,ite_eq_right hm,angle,he];ring)).symm

end Rates

end PL01.Family.RealSigns
