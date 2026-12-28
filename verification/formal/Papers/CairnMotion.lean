import Papers.CairnTip
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}
variable {G : Aim D}
namespace Speed
variable (T : Speed G)

lemma fits_height (s H : ℝ) (h : H∈Icc (1/2:ℝ) 1) (x : ℝ)
    (hf : T.fast s H x<0) : ‖T.tip s H x‖^2≤2*H := by
  rw [T.tip_norm]
  have hp : 0≤H := (by norm_num : (0:ℝ)≤1/2).trans h.1
  linarith only [mul_le_mul_of_nonneg_left h.2 hp,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hf.le]

lemma travel :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ H∈Icc (1/2:ℝ) 1,∀ x∈Icc (0:ℝ) T.size,
      Trails.Motion (s^3) (T.gain*s^2) H (D.startPoint G.γ s) (T.axis s) (s • T.drive x) := by
  let S := Icc (1/2:ℝ) 1 ×ˢ Icc (0:ℝ) T.size
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hf := strict_region (f:=fun s p => T.fast s p.1 p.2) (g:=fun _ _ => 0)
    hc (by unfold fast drive;fun_prop) continuous_const (fun _ h => T.fast_zero _ h.1)
  have ha := pos_region (f:=fun s p => ⟪e₀,T.tip s p.1 p.2⟫) hc
    (by unfold tip drive axis;fun_prop) (fun _ h => T.head_pos _ h.1)
  have hh := (show Continuous (fun s => T.gain*s^2) by fun_prop).continuousAt.eventually
    (gt_mem_nhds (show T.gain*(0:ℝ)^2<1 by norm_num))
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds,ha.filter_mono nhdsWithin_le_nhds,
    hh.filter_mono nhdsWithin_le_nhds,(D.amp_positive G.γ).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hv ht hw hp hs H hH x hx
  have hk := mem_Ioi.mp hs
  have hg := T.gain_pos
  refine ⟨by positivity,⟨by positivity,le_of_lt hw⟩,(by norm_num : (0:ℝ)≤1/2).trans hH.1,
    T.slow (le_of_lt hw) hH,?_,?_,?_⟩
  · rw [T.tip_eq hk]
    exact T.fits_height s _ hH _ (hv (H,x) ⟨hH,hx⟩)
  · rw [startPoint,axis,real_inner_smul_left,real_inner_smul_right,pole,e₀_quad]
    have := xp
    positivity
  rw [T.tip_eq hk,startPoint,real_inner_smul_left]
  exact mul_nonneg hp.le (ht (H,x) ⟨hH,hx⟩).le

lemma individual (i : D.Id) :
    ∀ᶠ s in 𝓝 (0:ℝ),∀ ρ∈stdSimplex ℝ D.Id,∀ x∈Icc (0:ℝ) T.size,
      ⟪D.plane G.γ s i,T.drive x⟫<
        (1-D.weight i)*x+s*(D.billAt G.γ s ρ i-D.weight i*D.cost) ∧
      ⟪D.plane G.γ s i,T.drive x⟫<(1-D.weight i)*x := by
  have hc := (isCompact_stdSimplex ℝ D.Id).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=T.size))
  apply (uniform (P:=fun s p => ⟪D.plane G.γ s i,T.drive p.2⟫<
    (1-D.weight i)*p.2+s*(D.billAt G.γ s p.1 i-D.weight i*D.cost) ∧
    ⟪D.plane G.γ s i,T.drive p.2⟫<(1-D.weight i)*p.2) hc ?_).mono
    (fun _ h ρ hρ x hx => h (ρ,x) ⟨hρ,hx⟩)
  intro p _
  have h₁ : Continuous (fun z : ℝ × (D.Id → ℝ) × ℝ => ⟪D.plane G.γ z.1 i,T.drive z.2.2⟫) := by
    unfold plane drive split diff
    fun_prop
  have h₂ : Continuous (fun z : ℝ × (D.Id → ℝ) × ℝ => (1-D.weight i)*z.2.2+
      z.1*(D.billAt G.γ z.1 z.2.1 i-D.weight i*D.cost)) := by
    unfold billAt diff Rbar avg
    fun_prop
  have h₃ : Continuous (fun z : ℝ × (D.Id → ℝ) × ℝ => (1-D.weight i)*z.2.2) := by fun_prop
  exact (h₁.continuousAt.eventually_lt h₂.continuousAt
    (by simp [T.drive_plane,T.pos])).and (h₁.continuousAt.eventually_lt h₃.continuousAt
      (by simp [T.drive_plane,T.pos]))
end Speed

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
