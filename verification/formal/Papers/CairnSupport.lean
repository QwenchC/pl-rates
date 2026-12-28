import Papers.CairnMotion
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}

lemma avg_slack (γ s l : ℝ) (ρ : D.Id → ℝ) {w : D.Id → ℝ} (hw : Prob w) :
    avg w (fun i => D.slack γ s l ρ (D.support γ s i))=
    D.slack γ s l ρ (D.activeWall γ s w) := by
  simp only [slack,support,activeWall,avg_sub,avg_add,hw.const,avg_scale,mix_inner,mixed γ s hw]

lemma avg_pay (γ s l : ℝ) (ρ : D.Id → ℝ) (u v : Base) {w : D.Id → ℝ}
    (hw : Prob w) (hh : ∀ i,Trails.Pays (D.lift γ s l ρ) v u
      (D.level γ s l ρ) (D.support γ s i)) :
    Trails.Pays (D.lift γ s l ρ) v u (D.level γ s l ρ) (D.activeWall γ s w) := by
  have h₁ := hw.ge (f:=fun i => ⟪D.plane γ s i,v⟫) (t:=1)
    (fun i _ => (hh i).1)
  have h₂ := hw.ge (f:=fun i => D.slack γ s l ρ (D.support γ s i)) (t:=0)
    (fun i _ => sub_nonneg.mpr (hh i).2.1)
  have h₃ := hw.compare (f:=fun i => ⟪D.plane γ s i,u⟫)
    (g:=fun i => D.slack γ s l ρ (D.support γ s i)) (fun i _ => (hh i).2.2)
  rw [mix_inner,mixed _ _ hw] at h₁ h₃
  rw [avg_slack _ _ _ _ hw,slack] at h₂ h₃
  exact ⟨h₁,sub_nonneg.mp h₂,h₃⟩

lemma amp_side (h : D.Run γ s l ρ) (hp : 0≤D.amplitude γ s) :
    ⟪D.startPoint γ s,D.startPoint γ s⟫≤⟪D.startPoint γ s,D.lift γ s l ρ⟫ := by
  rw [startPoint,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_e₀,one_pow,mul_one]
  exact mul_le_mul_of_nonneg_left h.side_pos hp
namespace Aim
variable (G : Aim D)

def menu (s : ℝ) : Set (Base × ℝ) := {z |
    (∃ i,z=D.support G.γ s i) ∨ (∃ ρ,Prob ρ ∧ z=D.activeWall G.γ s ρ) ∨
    ∃ w∈G.box.arena,z=G.lip s w.1 w.2}

lemma covered (s l : ℝ) (ρ : D.Id → ℝ) (u v : Base)
    (h₁ : ∀ i,Trails.Pays (D.lift G.γ s l ρ) v u
      (D.level G.γ s l ρ) (D.support G.γ s i))
    (h₂ : ∀ w∈G.box.arena,Trails.Pays (D.lift G.γ s l ρ) v u
      (D.level G.γ s l ρ) (G.lip s w.1 w.2)) :
    ∀ z∈G.menu s,Trails.Pays (D.lift G.γ s l ρ) v u (D.level G.γ s l ρ) z := by
  rintro _ (⟨i,rfl⟩|⟨q,hq,rfl⟩|⟨w,hw,rfl⟩)
  · exact h₁ _
  · exact avg_pay _ _ _ _ _ _ hq h₁
  exact h₂ _ hw

def ready (δ s l : ℝ) (ρ : D.Id → ℝ) :=
  Trails.fits (δ^2) (D.startPoint G.γ s) {(0:Base)} (G.menu s)
    (D.lift G.γ s l ρ) (D.level G.γ s l ρ)

lemma prepare {f : Base} {d : ℝ} (h : D.Run G.γ s l ρ) (hp : 0≤D.amplitude G.γ s)
    (hm : Trails.Motion (δ^2) d (Trails.level (δ^2) (D.level G.γ s l ρ)) (D.startPoint G.γ s) f U)
    (h₁ : ∀ i,Trails.Pays (D.lift G.γ s l ρ) f U (D.level G.γ s l ρ) (D.support G.γ s i))
    (h₂ : ∀ w∈G.box.arena,Trails.Pays (D.lift G.γ s l ρ) f U
      (D.level G.γ s l ρ) (G.lip s w.1 w.2)) :
    G.ready δ s l ρ :=
  hm.fits (amp_side h hp) (by simp [Trails.Perp]) (by simp [Trails.Perp])
    (by simp [Trails.Perp]) (G.covered _ _ _ _ _ h₁ h₂)
end Aim

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
