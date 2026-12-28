import Papers.GladeFold
import Papers.GladeOrdinary
open Real Set Filter Finset
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Ladder
variable {ι κ₀ : Type} [Fintype ι] [Fintype κ₀]
variable {f g ρ q v w u : ι → ℝ} {x y z c d b r s t e u₀' ℓ α m₁ : ℝ}

namespace Alignment
variable {D : Deck} (F : Alignment ι κ₀ D)
variable {p : ι ⊕ κ₀ → ℝ} {M : Book ι κ₀} {J : Chart ι κ₀}

omit [Fintype κ₀]
lemma optimize (hx : x∈Ico (0:ℝ) 1) (hr : Prob ρ)
    (h : (F.book d e).Select x ρ) : D.AtBend (F.spread ρ) (x/(1-x)) := by
  have ht := sub_pos.mpr hx.2
  refine ⟨F.prob hr,F.full ρ,div_nonneg hx.1 ht.le,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := D.wt_full hi
  obtain ⟨i,rfl⟩ := F.left.surjective j
  apply le_of_mul_le_mul_left _ ht
  rw [F.extend_sum,←avg_scale]
  have he : (fun j => (1-x)*D.motion (F.spread ρ) (x/(1-x)) (D.tip (F.left j)))=
      (F.book d e).motion x ρ := funext fun _ => (F.ineq hx.2 _ _ d e).symm
  rw [he,←F.ineq hx.2 i ρ d e]
  exact h i

lemma active (hd : d<D.S.goal) (he : D.ε<e) (hx : x∈Ico (0:ℝ) 1) (hr : Prob ρ)
    (h : (F.book d e).Select x ρ) : (F.book d e).GoodTurn x ρ := by
  have H₀ := F.optimize hx hr h
  have h₁ := H₀.success
  have h₂ := H₀.bracket.1
  rw [Deck.worked,Deck.threshold,H₀.value,D.one_target,div_one,F.rad d e,F.pay d e] at h₁
  rw [F.time d e] at h₂
  refine ⟨by change 0<_+e;linarith only [he,h₁],?_⟩
  have ht := sub_pos.mpr hx.2
  have hw := mul_lt_mul_of_pos_right (hd.trans_le h₂) ht
  rw [add_mul,mul_assoc Noise.M,div_mul_cancel₀ _ ht.ne'] at hw
  exact hw

lemma edge (d e : ℝ) (he : 0<e) (hr : Prob ρ)
    (h : (F.book d e).Select 1 ρ) : (F.book d e).GoodTurn 1 ρ := by
  have hz := h F.chart.far
  have hf : F.left F.chart.far=⟨_,D.chain.left⟩ := by simp [chart]
  have hh : (F.book d e).time F.chart.far=0 := by
    rw [book];dsimp only;rw [hf];exact D.last_time
  rw [show (F.book d e).motion 1 ρ=(F.book d e).time by ext i;simp [Book.motion],hh] at hz
  have hi (i : ι) : 0≤(F.book d e).time i := D.time_nn (D.tip (F.left i))
  have hu : OracleGame.Ladder.avg ρ (F.book d e).time=0 := hz.antisymm (hr.ge fun _ _ => hi _)
  have hs : ∀ i,0<ρ i → (F.book d e).zprice i=0 := by
    intro i h₀
    have hk := (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (hr.pos i) (hi i))).mp hu i (mem_univ _))).resolve_left h₀.ne'
    have hv : D.tip (F.left i)=D.last := D.except rfl hk
    change D.P (D.tip (F.left i))=0
    rw [hv];exact D.zero_pt.1
  refine ⟨?_,by simpa using mp⟩
  rw [hr.same hs]
  exact add_pos_of_nonneg_of_pos (by have := bp;positivity) he
end Alignment

end PL01.Family.Coin.Noise.Compute
