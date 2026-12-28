import Family.DArc
/-! Combining radial support and the projected zero-height wall. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Radial
open Interp Interp.PairTest intervalIntegral
variable {p t u r c T S a : ℝ} {g w x y z : E}

variable {μ e d h b C : ℝ}

lemma scale (hp : 0 ≤ p) (hp' : p < 1) (hc : Critical p c)
    (hb : 0 < b) (hh : 0 ≤ h) 
    (hS : 0 ≤ S) (hr : r ≤ p*h+(1-p)*b*extent 0 (h/b))
    (hl : (1+p)*b^2 ≤ S^2+2*h*r) : r ≤ extent p c/c*(h+S) := by
  have hr' : r/b ≤ extent p (h/b) := by
    rw [div_le_iff₀ hb]
    unfold extent at hr ⊢
    have hh' : h/b*b=h := div_mul_cancel₀ h hb.ne'
    linarith only [hr,hh',congrArg (fun v => p*v) hh']
  have hl' : 1+p ≤ (S/b)^2+2*(h/b)*(r/b) := by
    field_simp
    linarith
  have hi := combine hp hp' hc (div_nonneg hh hb.le) (div_nonneg hS hb.le) hr' hl'
  rw [←add_div,←mul_div_assoc,div_le_div_iff_of_pos_right hb] at hi
  exact hi

def Normal (f : E → ℝ) (x z : E) :=
  f z=0 ∧ ∀ u, f u=0 → ⟪x-z,u-z⟫ ≤ 0

def Bound (μ C : ℝ) (x z g : E) (f : ℝ) :=
  μ*‖x-z‖^2 ≤ C*(⟪g,x-z⟫ + ‖x-z‖ * √(‖g‖^2-2*μ*f))

omit [CompleteSpace E] in
lemma upper (hp : 0 ≤ p) (hp' : p < 1) (hc : Critical p c)
    (hμ : 0 < μ) (ha : 0 < a) (haa : μ=(1-p)*a)
    (hg : 0 < ‖g‖) (hx : 0 < ‖x-z‖)
    (he : 0 ≤ e) (hb : a*r ≤ ‖g‖) (hr : 0 ≤ r)
    (hpl : 2*μ*d ≤ ‖g‖^2)
    (hleft : 2*p*‖g‖^2+2*μ*e ≤ 2*μ*⟪g,x-z⟫)
    (heq : 2*μ*d=p*‖g‖^2 + 2*μ*e)
    {D : ℝ → E} (hD : Tail g a r D)
    (hproj : μ*‖x-z‖^2 ≤ p*⟪g,x-z⟫+μ*⟪x-z,D 0⟫) :
    Bound μ (extent p c/c) x z g d := by
  let w := ‖x-z‖⁻¹ • (x-z)
  have hw : ‖w‖=1 := by
    rw [show w=_ by rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity),inv_mul_cancel₀ hx.ne']
  have hgw : ⟪g,w⟫*‖x-z‖=⟪g,x-z⟫ := by
    unfold w
    rw [real_inner_smul_right,←div_eq_inv_mul,div_mul_cancel₀ _ hx.ne']
  have hwd : ⟪w,D 0⟫*‖x-z‖=⟪x-z,D 0⟫ := by
    unfold w
    rw [real_inner_smul_left,←div_eq_inv_mul,div_mul_cancel₀ _ hx.ne']
  have h0 : 0 ≤ ⟪g,w⟫ :=
    nonneg_of_mul_nonneg_left (by
      rw [hgw]
      apply nonneg_of_mul_nonneg_right _ hμ
      linarith only [hleft,mul_nonneg hp (sq_nonneg ‖g‖),mul_nonneg hμ.le he]) hx
  have h1 := real_inner_le_norm g w
  rw [hw,mul_one] at h1
  have hi := support hD hw hg ha hr hb rfl
    ⟨div_nonneg h0 hg.le,(div_le_one hg).mpr h1⟩
  have hj : μ*‖x-z‖ ≤ p*⟪g,w⟫+μ*⟪w,D 0⟫ := by
    apply le_of_mul_le_mul_right _ hx
    rw [add_mul,mul_assoc p,hgw,mul_assoc μ ⟪w,D 0⟫,hwd]
    linarith only [hproj]
  have hk : μ*‖x-z‖ ≤ p*⟪g,w⟫+(1-p)*‖g‖*extent 0 (⟪g,w⟫/‖g‖) := by
    rw [haa] at hj ⊢
    linarith only [hj,mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hp'.le)]
  have hl : (1+p)*‖g‖^2 ≤ (√(‖g‖^2-2*μ*d))^2+2*⟪g,w⟫*(μ*‖x-z‖) := by
    rw [sq_sqrt (sub_nonneg.mpr hpl)]
    linarith only [heq,hleft,congrArg (fun v => μ*v) hgw]
  have hm := mul_le_mul_of_nonneg_right
    (scale hp hp' hc hg h0 (sqrt_nonneg _) hk hl) hx.le
  rw [mul_assoc _ (_+_) _,add_mul,hgw] at hm
  unfold Bound
  linarith only [hm]
