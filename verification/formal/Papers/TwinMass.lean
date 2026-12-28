import Papers.TwinApproach
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {R : Couple N p.val} {S : Device N i}

variable {ι : Type*} {L : Filter ι} {X : ι → RunSpace N} {h : ι → ℝ}

lemma mass_at (hn : 0<N) : ContDiffAt ℝ ω Saddle.mass (seed N) :=
  mass_cda (Q:=id) contDiffAt_id (regular_diag (share_pos hn) _)

lemma drift_scale (r : ℝ) (M : Mat N) : drift (r • M)=r*drift M := by
  unfold drift form act
  simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma mass_tangent (hn : 0<N) (M : Mat N) :
    fderiv ℝ Saddle.mass (seed N) M= -drift M := by
  have h := ((mass_at hn).differentiableAt (by simp)).hasFDerivAt
  exact (deriv_ray h M).unique (mass_d hn (by simp) (linear_d _ _))

namespace Approach
variable (I : Approach L X h Z a b)
include I

lemma matrix_limit (K : Germ N k) (p : Ix N) (η : ℝ) (i : ℕ) :
    Tendsto (fun j => (data K i p η (X j)).2.1) L (𝓝 (seed N)) :=
  continuousAt_fst.tendsto.comp (I.panel_lim K p η i)

lemma matrix_change (K : Germ N k) (p : Ix N) (η : ℝ) (hi : i≤N) :
    Tendsto (fun j => (h j)⁻¹ • ((data K i p η (X j)).2.1-matrix (K.block (X j).1.1))) L
      (𝓝 (b • basic (wind p η Z))) := by
  have ht := continuousAt_fst.tendsto.comp (I.change K p η hi)
  simpa only [Function.comp_def,Prod.smul_fst,Prod.fst_sub,issue,panel,response,
    strain_initial] using ht

lemma mass_shift (K : Couple N k) (hz : triangular Z) (p : Ix N) (η : ℝ) (hi : i≤N) :
    Tendsto (fun j => (Saddle.mass (data K.toGerm i p η (X j)).2.1-Saddle.mass (K.mat (X j).1.1))/h j)
      L (𝓝 0) := by
  have h₁ := (mass_at K.npos).hasStrictFDerivAt (by simp)
  have h₂ : Tendsto (fun j => K.mat (X j).1.1) L (𝓝 (seed N)) := by
    simpa only [K.matrix0,Function.comp_def] using K.mat_cda.continuousAt.tendsto.comp I.small
  have he := motion_limit h₁ (I.matrix_limit K.toGerm p η i) h₂ I.nz (I.matrix_change K.toGerm p η hi)
  rw [mass_tangent K.npos,drift_scale,drift_basic (good_wind hz _ _),mul_zero,neg_zero] at he
  simpa only [div_eq_inv_mul,smul_eq_mul] using he
end Approach

end PL01.Family.Coin.Fixed.Core.Star
