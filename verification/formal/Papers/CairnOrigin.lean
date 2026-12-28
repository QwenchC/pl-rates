import Papers.CairnTravel
import Papers.CairnFlat
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}
open Trails Interp
variable {F : Smooth Hidden.Base} {G : Aim D}

namespace Aim
variable (G)
def cloud (δ s : ℝ) :=
  Trails.cone δ (D.startPoint G.γ s) {(0:Hidden.Base)} (G.menu s)

def Ready (δ s : ℝ) := ∀ l ρ,D.Run G.γ s l ρ → G.ready δ s l ρ

lemma head_read (h : G.Ready δ s) :
    fits (δ^2) (D.startPoint G.γ s) {(0:Hidden.Base)} (G.menu s)
      (D.spike G.γ s) (EA (D.spike G.γ s)) := by
  obtain ⟨ρ,H⟩ := D.run G.γ s (show (0:ℝ)≤0 from le_rfl)
  have hu := H.position
  rw [zero_mul] at hu
  have hx := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hu.antisymm (sq_nonneg _))))
  have hh : D.level G.γ s 0 ρ=EA (D.spike G.γ s) := by
    have hp := H.test D.head
    conv_rhs at hp => rw [dual,D.head_slow,hx,sub_self,inner_zero_right,mul_zero,add_zero]
    have hm := H.balance
    rw [hx,sub_self,inner_zero_right,add_zero] at hm
    rw [Deck.level]
    linarith only [hp,hm,mul_nonneg (sq_nonneg s) H.charge_nn]
  have hr := h _ _ H
  rwa [ready,hx,hh] at hr

lemma origin (h : G.Ready δ s) (u : Solution (G.cloud δ s) F) :
    F.g 0= -(δ • D.spike G.γ s) ∧ F.f 0=1 := by
  have hx := G.head_read h
  have he : Trails.origin (D.spike G.γ s)∈G.menu s :=
    Or.inl ⟨D.head,(D.head_support _ _).symm⟩
  have hm := u.read (mem_singleton _) hx (show D.spike G.γ s=(0:Base)+D.spike G.γ s by simp) he rfl
  simp only [Reads,smul_zero,zero_add,zero_sub] at hm
  refine ⟨hm.1,?_⟩
  rw [hm.2,Trails.level,EA,real_inner_self_eq_norm_sq,norm_neg,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma read (h : G.ready δ s l ρ) (H : D.Run G.γ s l ρ)
    (u : Solution (G.cloud δ s) F) :
    F.g (δ • l • e₀)= -(δ • D.reply G.γ s ρ) := by
  have hx : D.activeWall G.γ s ρ ∈ G.menu s := Or.inr (Or.inl ⟨ρ,H.prob,rfl⟩)
  have hh := u.read (mem_singleton _) h (show D.lift G.γ s l ρ=
    l • e₀+D.reply G.γ s ρ from rfl) (b:=(D.activeWall G.γ s ρ).2) hx H.touch
  simpa using hh.1
end Aim

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
