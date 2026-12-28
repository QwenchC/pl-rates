import Papers.SharpTurn
/-! The remaining branch uses a saturated chord in an auxiliary plane. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.Anchor
open PG (R2 dot norm2)
variable {a l T d r t s b c p k : ℝ}

namespace Lens
variable (H : Lens a l d T)
include H

lemma chord {w g : E} (hg : ‖g‖^2=d+l*a*T^2) (hw : ‖w‖^2 ≤ d-l*(a-l)*T^2)
    (hd : ‖g-w‖ ≤ l*T) : Fits a l d T w g := by
  let q := (‖g‖^2-‖w‖^2+(l*T)^2)/(2*l*T)
  have hl := H.hl;have ht := H.ht;have ha := H.ha
  have hp : 0 < 2*l*T := by positivity
  have qid := div_mul_cancel₀ (‖g‖^2-‖w‖^2+(l*T)^2) hp.ne'
  change q * (2*l*T)=_ at qid
  have ql : a*T ≤ q := by apply le_of_mul_le_mul_right _ hp;linarith
  have qh : q ≤ ‖g‖ := by
    have he := (norm_sub_norm_le g w).trans hd
    have hsq := pow_le_pow_left₀ (show 0 ≤ ‖g‖-l*T by
      have hx : a*T ≤ ‖g‖ := le_of_sq_le_sq (by linarith [H.hd]) (norm_nonneg _)
      linarith [mul_lt_mul_of_pos_right H.gap ht])
      (show ‖g‖-l*T ≤ ‖w‖ by linarith) 2
    apply le_of_mul_le_mul_right _ hp;linarith
  let B := √(‖g‖^2-q^2)
  let X := fun t : ℝ => polar 0 B (q+l*(t-T))
  have bs : B^2=‖g‖^2-q^2 := sq_sqrt (sub_nonneg.mpr
    (pow_le_pow_left₀ ((mul_pos ha ht).le.trans ql) qh 2))
  have on (t : ℝ) : ‖X t‖^2=‖g‖^2-q^2+(q+l*(t-T))^2 := by unfold X;rw [mag,bs]
  have g' : ‖X T‖=‖g‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [on];ring
  have w' : ‖X 0‖=‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [on];linarith
  have len (s t : ℝ) : ‖X s-X t‖=l*|s-t| := by
    unfold X polar
    rw [add_sub_add_left_eq_sub,← sub_smul,add_sub_add_left_eq_sub,← mul_sub,
      sub_sub_sub_cancel_right,norm_smul,ns,mul_one,Real.norm_eq_abs,abs_mul,abs_of_pos hl]
  have hu := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hh := congrArg (·^2) (len T 0)
  rw [sub_zero,abs_of_pos ht,norm_sub_sq_real,g',w'] at hh
  rw [norm_sub_sq_real] at hu
  refine transport g' w' (by linarith) ⟨X,rfl,rfl,fun t _ s _ => (len t s).le,?_⟩
  intro t ht'
  rw [on,hg]
  have hi := mul_nonneg (mul_pos hl H.diff).le (sq_nonneg (t-T))
  have hj := mul_nonneg (mul_nonneg hl.le (sub_nonneg.mpr ql)) (sub_nonneg.mpr ht'.2)
  linarith

end Lens

end Interp.Anchor
end PL01.Family
