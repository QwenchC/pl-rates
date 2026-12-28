import Papers.CairnAdapt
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

def wins (s : ℝ) :=
    0<D.amplitude G.γ s ∧
    ‖D.startPoint G.γ s-D.spike G.γ s‖≤(D.S.c+G.ξ)*s^2*‖D.spike G.γ s‖ ∧ Covers G s

lemma eventually : ∀ᶠ s in 𝓝[>] (0:ℝ),G.wins s := by
  filter_upwards [G.first,G.readings,(D.amp_positive G.γ).filter_mono nhdsWithin_le_nhds]
    with s he hh hp
  exact ⟨hp,he,fun _ _ hr => (hh _ _ hr).1⟩

theorem local_instance (h : G.wins s) (hl : G.Ready δ s) (hd : 0<δ) :
    ∃ F : Smooth Hidden.Base,Guard F (δ • D.startPoint G.γ s)
      (δ^2/(1+δ^2)) ((D.S.c+G.ξ)*s^2) (1-δ^2*G.J₀ s) := by
  have hh := G.head_read hl
  obtain ⟨F,hF,h₀⟩ := hh.realize hd
  have u : Solution (G.cloud δ s) F := h₀
  obtain ⟨hg,hv⟩ := G.origin hl u
  have hp : 0<δ^2/(1+δ^2) := by positivity
  have hn : ∀ x,0≤F.f x := fun x => hF.2.2.1 (mem_range_self x)
  obtain ⟨z,hz,_⟩ := Relative.Quadratic.growth hp hF.2.1 hF.1 hn 0
  refine ⟨F,⟨hF.2.1,hF.1,hn,z,hz⟩,hv,?_,?_,h.2.2.output hl h.1 hd u⟩
  · apply norm_pos_iff.mp
    rw [startPoint,norm_smul,norm_smul,norm_e₀,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hd,abs_of_pos h.1,mul_one]
    exact mul_pos hd h.1
  rw [hg,←sub_eq_add_neg,←smul_sub,norm_neg,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  exact (mul_le_mul_of_nonneg_left h.2.1 hd.le).trans_eq (by ring)

theorem win (h : G.wins s) (hl : G.Ready δ s) (hd : 0<δ)
    (he : (D.S.c+G.ξ)*s^2<ε) :
    1-δ^2*G.J₀ s≤OracleGame.V (δ^2/(1+δ^2)) ε := by
  obtain ⟨_,hc⟩ := G.local_instance h hl hd
  have hp : 0<δ^2/(1+δ^2) := by positivity
  have ht := G.positive
  exact hc.lower ⟨hp,(div_le_one (by positivity)).mpr (by linarith),by norm_num,hp.le⟩
    (by positivity) he

theorem guaranteed (hg : G.γ<√(a*G.δ/W)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ ε,(D.S.c+G.ξ)*s^2<ε → game s ε≤G.J₀ s := by
  obtain ⟨T⟩ := speed G hg
  filter_upwards [T.realize,G.eventually,self_mem_nhdsWithin] with s h hw hs ε he
  have ht := mem_Ioi.mp hs
  have hd : 0< s*√s := by positivity
  have e : (s*√s)^2=s^3 := by rw [mul_pow,sq_sqrt ht.le,←pow_succ]
  have hc := G.win hw (fun l ρ hr => h l ρ hr _ e) hd he
  rw [game,ratio,div_le_iff₀ (sq_pos_of_pos hd)]
  linarith only [hc]

theorem very_noisy (hg : G.γ=0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ η∈Ioc (0:ℝ) s,∀ ε,(D.S.c+G.ξ)*s^2<ε → game η ε≤G.J₀ s := by
  filter_upwards [G.direct hg,G.eventually] with s h hw η hη ε he
  have ht := hη.1
  have hd : 0<η*√η := by positivity
  have e : (η*√η)^2≤ s^3 := by
    rw [mul_pow,sq_sqrt ht.le,←pow_succ]
    exact pow_le_pow_left₀ ht.le hη.2 _
  have hc := G.win hw (fun l ρ hr => h l ρ hr _ hd e) hd he
  rw [game,ratio,div_le_iff₀ (sq_pos_of_pos hd)]
  linarith only [hc]
end Aim

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
