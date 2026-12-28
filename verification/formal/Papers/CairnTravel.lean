import Papers.CairnSupport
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

lemma tip_cost :
    ∀ᶠ s in 𝓝 (0:ℝ),∀ w∈G.box.arena,∀ x∈Icc (0:ℝ) T.size,
      ⟪barrier G.γ s w.1 w.2,T.drive x⟫<T.size-x := by
  have hc := G.box.compact.prod (isCompact_Icc (a:=(0:ℝ)) (b:=T.size))
  apply (strict_region (f:=fun s p => ⟪barrier G.γ s p.1.1 p.1.2,T.drive p.2⟫)
    (g:=fun _ p => T.size-p.2) hc (by unfold drive;fun_prop) (by fun_prop) ?_).mono
    (fun _ h w hw x hx => h (w,x) ⟨hw,hx⟩)
  intro p _
  rw [T.drive_output]
  exact sub_lt_self _ T.pos

lemma charge_input :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ l ρ,D.Run G.γ s l ρ → ∀ x∈Icc (0:ℝ) T.size,
      s*x≤D.inFee G.γ s l ρ → ∀ i,
        ⟪D.plane G.γ s i,s • T.drive x⟫ ≤ D.slack G.γ s l ρ (D.support G.γ s i) := by
  filter_upwards [(eventually_all.mpr T.individual).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s h hs l ρ hr x hx he i
  have hh := h i _ hr.prob x hx
  rw [real_inner_smul_right]
  rcases (D.weight_mem i).2.eq_or_lt with h₀|h₀
  · rw [h₀,sub_self,zero_mul] at hh
    exact (mul_nonpos_of_nonneg_of_nonpos (mem_Ioi.mp hs).le hh.2.le).trans (hr.nn i)
  have ht : D.time i=0 := by
    rcases i with _|⟨i|i⟩
    · rfl
    · exact (lt_irrefl (1:ℝ) h₀).elim
    rfl
  rw [D.endpoints _ _ _ _ _ ht]
  linarith only [mul_le_mul_of_nonneg_left hh.1.le (mem_Ioi.mp hs).le,
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h₀.le),
    mul_nonneg (D.weight_mem i).1 hr.b_nn]

include T in
lemma realize :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ l ρ,D.Run G.γ s l ρ → ∀ δ,δ^2=s^3 → G.ready δ s l ρ := by
  filter_upwards [T.travel,T.charge_input,T.tip_cost.filter_mono nhdsWithin_le_nhds,
    G.give T.size_mem,D.heights G.γ,(D.amp_positive G.γ).filter_mono nhdsWithin_le_nhds,
    T.oriented.filter_mono nhdsWithin_le_nhds,G.out_nonneg,self_mem_nhdsWithin]
    with s hv hi hc ha he hp ho hl hs l ρ H δ hδ
  obtain ⟨x,hx,h₁,h₂⟩ := ha l ρ H
  have hb := mem_Ioi.mp hs
  have hm : Trails.level (δ^2) (D.level G.γ s l ρ)∈Icc (1/2:ℝ) 1 := by
    rw [Trails.level,hδ]
    exact ⟨(he l ρ H).2,add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg hb.le _) (he l ρ H).1)⟩
  have h := hv _ hm x hx
  rw [←hδ] at h
  refine G.prepare H hp.le h (fun i => ⟨ho _ (D.pole_plane _ hb.le i),
    sub_nonneg.mp (H.nn i),hi l ρ H _ hx h₁ i⟩) ?_
  intro w hw
  refine ⟨ho _ (pole_barrier _ _ _ _).ge,sub_nonneg.mp (hl l ρ H w hw),?_⟩
  change ⟪barrier G.γ s w.1 w.2,s • T.drive x⟫≤G.right s l ρ w.1 w.2
  rw [real_inner_smul_right]
  exact (mul_le_mul_of_nonneg_left (hc w hw x hx).le hb.le).trans (h₂ w hw)
end Speed

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
