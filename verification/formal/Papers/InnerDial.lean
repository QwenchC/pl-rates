import Papers.Torque
/-! Compact subintervals strictly before the last physical time. -/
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
variable {A B : E × ℝ}
open scoped Classical
variable {Λ : Finset (E × ℝ)}
open Anchor (bar)
namespace Slide
variable {H : Trace P δ} (G : H.Slide A a b)
include G
variable [FiniteDimensional ℝ E]

lemma inner (hs : s ∈ Ioo a b) (ht : H.τ s < H.τ b) :
    Interior P.a P.l (H.D A) (H.τ s) := by
  have hp := H.positive_time (G.toMoving.open_in hs)
  exact ⟨P.hl,P.ha,hp,(mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ht hp.le (by decide : 2≠0))
    (mul_pos (P.hl.trans_lt P.ha) (sub_pos.mpr P.ha))).trans_le G.bound⟩

lemma frame (hs : s ∈ Ioo a b) (ht : H.τ s < H.τ b) :
    Ortho (H.Mdir A s) (H.V s) := by
  have hn : 0 < H.bval A s := (G.inner hs ht).bp
  have he : ‖H.aux A s‖=H.bval A s := by
    apply (sq_eq_sq₀ (norm_nonneg _) hn.le).mp
    exact (G.orth hs).2.trans (G.inner hs ht).bs.symm
  have hv := H.normV (G.move s hs)
  refine ⟨?_,hv,?_⟩
  · rw [Mdir,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),he,inv_mul_cancel₀ hn.ne']
  rw [Mdir,aux,real_inner_smul_left,inner_sub_left,real_inner_smul_left,(G.orth hs).1,
    real_inner_self_eq_norm_sq,hv];ring

lemma turn : ∀ᵐ s : ℝ, s ∈ Ioo a b → H.τ s < H.τ b → H.Turn A s := by
  filter_upwards [H.jets,G.on] with s hj hm hs ht
  exact ⟨hj (G.toMoving.open_in hs),G.balance,G.move s hs,G.inner hs ht,
    (hm hs).2.2.1,(hm hs).2.2.2⟩

lemma regular (hu : a < u) (hv : v < b) (ht : H.τ v < H.τ b) :
    Regular (H.first A) u v ∧ Regular (H.second A) u v := by
  have h₀ := G.lo.trans hu.le
  have h₁ := hv.le.trans G.hi
  have hr (s : ℝ) (hs : s ∈ Icc u v) : s ∈ Ioo a b := ⟨hu.trans_le hs.1,hs.2.trans_lt hv⟩
  have hi (s : ℝ) (hs : s ∈ Icc u v) := G.inner (hr _ hs)
    ((H.increasing (G.sub (Ioo_subset_Icc_self (hr _ hs))) ⟨h₀.trans (hs.1.trans hs.2),h₁⟩
      hs.2).trans_lt ht)
  have vt : Regular H.V u v := by
    apply ((H.LR.pair H.LU).sub h₀ h₁).compose (fun p => p.1⁻¹ • p.2)
    intro s hs
    exact (contDiffAt_fst.inv (H.rpos (G.move s (hr s hs))).ne').smul contDiffAt_snd
  have htau := H.Lτ.sub h₀ h₁
  have ht' : Regular (H.phase A) u v :=
    htau.compose (spin P.a P.l (H.D A)) fun r h => (hi r h).smooth_spin
  have hn : Regular (H.bval A) u v :=
    htau.compose (bar P.a P.l (H.D A)) fun r h => (hi r h).smooth_bar
  have hq : Regular (H.aux A) u v :=
    (((H.LY.sub h₀ h₁).pair htau).pair vt).compose
      (fun w => P.l • w.1.1+A.1-(P.a*w.1.2) • w.2) (by intro s _;fun_prop)
  have hd : Regular (H.Mdir A) u v := by
    apply (hn.pair hq).compose (fun p => p.1⁻¹ • p.2)
    intro s hs
    exact (contDiffAt_fst.inv (hi s hs).bp.ne').smul contDiffAt_snd
  have h := (ht'.pair hd).pair vt
  exact ⟨h.compose (fun p => one (-p.1.1) p.1.2 p.2) (by intro s _;unfold one;fun_prop),
    h.compose (fun p => two (-p.1.1) p.1.2 p.2) (by intro s _;unfold two;fun_prop)⟩

end Slide

end Trace

end PL01.Family.Interp.Billiard
