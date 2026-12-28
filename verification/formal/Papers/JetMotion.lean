import Papers.JetForce
/-! Taking one-sided secant limits in the running cost inequality. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory
namespace Trace
variable (H : Trace P δ)
namespace Jet
variable {H : Trace P δ} (J : H.Jet s)
include J

lemma speed : ‖deriv H.Y s‖ ≤ H.ρ s := by
  apply le_of_tendsto_of_tendsto
    (((hasDerivAt_iff_tendsto_slope.mp J.pos).mono_left (nhdsGT_le_nhdsNE s)).norm)
    ((hasDerivAt_iff_tendsto_slope.mp J.tau).mono_left (nhdsGT_le_nhdsNE s))
  filter_upwards [J.next] with t ht
  rw [slope_def_module,slope_def_field,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (sub_pos.mpr ht.2)),inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (H.sec J.mem ht.1 ht.2.le) (sub_pos.mpr ht.2).le

lemma earn (hz : ‖z‖ ≤ 1) :
    H.ρ s*gain (H.U s) z ≤ gain (H.U s) (deriv H.Y s) := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp J.tau).mono_left (nhdsGT_le_nhdsNE s)
  have hy := (hasDerivAt_iff_tendsto_slope.mp J.pos).mono_left (nhdsGT_le_nhdsNE s)
  have hb := J.total.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi s))
  have hr := (((tendsto_const_nhds (x:=H.U s)).inner (𝕜:=ℝ) hy).sub hy.norm).add
    (((ht.const_mul 2).const_mul H.K).mul (hb.sub_const (H.B s)))
  rw [sub_self,mul_zero,add_zero] at hr
  apply le_of_tendsto_of_tendsto (ht.mul_const (gain (H.U s) z)) hr
  filter_upwards [J.next] with t he
  have hp := sub_pos.mpr he.2
  have hh : (H.τ t-H.τ s)*gain (H.U s) z ≤ gain (H.U s) (H.Y t-H.Y s)+
      H.K*(2*(H.τ t-H.τ s))*(H.B t-H.B s) :=
    (H.law _ J.mem _ he.1 he.2.le).policy _ hz
  simp only [slope_def_field,slope_def_module,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    real_inner_smul_right,gain]
  unfold gain at hh
  field_simp
  linarith only [hh]

lemma travel (hw : 0 < H.W s) : deriv H.Y s=H.ρ s • H.V s := by
  rcases J.rho_nn.eq_or_lt with h|h
  · rw [← h,zero_smul]
    exact norm_eq_zero.mp (le_antisymm (J.speed.trans_eq h.symm) (norm_nonneg _))
  let z := (H.ρ s)⁻¹ • deriv H.Y s
  have hz : Wins (H.U s) z := by
    apply wins_iff.mpr
    constructor
    · unfold z
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_eq_div,div_le_one h]
      exact J.speed
    intro y hy
    have he : gain (H.U s) z=(H.ρ s)⁻¹*gain (H.U s) (deriv H.Y s) := by
      unfold z
      rw [gain,gain,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),
        real_inner_smul_right,mul_sub]
    rw [he,inv_mul_eq_div,le_div_iff₀ h,mul_comm]
    exact J.earn hy
  rw [V,← hz.dir hw]
  exact (smul_inv_smul₀ h.ne' _).symm

lemma follows (hw : 0 < H.W s) : HasDerivAt H.Y (H.ρ s • H.V s) s :=
  (J.travel hw) ▸ J.pos

end Jet

end Trace

end PL01.Family.Interp.Billiard
