import Papers.GladeSystem
open Real Set Filter Finset
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Ladder
variable {ι κ₀ : Type} [Fintype ι] [Fintype κ₀]
variable {f g ρ q v w u : ι → ℝ} {x y z c d b r s t e u₀' ℓ α m₁ : ℝ}

namespace Book
variable {J : Chart ι κ₀} {M : Book ι κ₀} {i j h k : ℚ}
  {p P : ι ⊕ κ₀ → ℝ} {σ : ι → ℝ}

namespace Sound
variable (A : M.Sound J c)
include A

lemma compare (j : κ₀) (hb : 0<b) (hu : b≤1) (hm : Solves (M.ax b) M.R J.idx b (1/b-1) p) :
    (b*J.loc j)^2*M.innerCost b p≤M.mixValue J b j := by
  let z := b*(J.loc j:ℝ)
  let t := mixLimit J b j
  have hz : 0<z := mul_pos hb (by exact_mod_cast J.pos j)
  have ht : 0≤ t := le_min hz.le (sub_nonneg.mpr hu)
  have he : t≤z := min_le_left _ _
  have hv : t≤1-b := min_le_right _ _
  have h₀ : t/z∈Icc (0:ℝ) 1 := ⟨div_nonneg ht hz.le,(div_le_one hz).mpr he⟩
  have hi : J.idx (.inr j)=J.loc j := rfl
  have h₁ : OracleGame.Ladder.avg (pair (t/z) (pure J.B) (pure (.inr j))) J.idx≤1/b-1 := by
    rw [avg_mix,avg_pure,avg_pure,J.zero,hi,mul_zero,zero_add,
      le_sub_iff_add_le,le_div_iff₀ hb]
    have hr : t/z*(J.loc j:ℝ)*b=t := by
      rw [mul_assoc,mul_comm (J.loc j:ℝ) b]
      exact div_mul_cancel₀ t hz.ne'
    linarith only [hr,hv]
  have h₂ := hm.least _ (mix_ok (pure_ok _) (pure_ok _) h₀) h₁
  refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg z)).trans_eq ?_
  change _=z*((z-t)*M.ax b J.B+t*M.ax b (.inr j))+b*(t*M.R (.inr j))^2/2
  rw [cost,avg_mix,avg_mix,avg_pure,avg_pure,avg_pure,avg_pure,A.farR]
  field_simp
  ring

lemma position (hb : 0<b) (hu : b≤1) (hm : Solves (M.ax b) M.R J.idx b (1/b-1) p) :
    M.Position J b p := by
  refine ⟨?_,?_,fun j => A.compare j hb hu hm⟩
  · rw [←le_div_iff₀' hb]
    linarith only [hm.bound]
  intro i
  have h₀ : 0≤1/b-1 := sub_nonneg.mpr ((le_div_iff₀ hb).mpr (by simpa using hu))
  have hh : OracleGame.Ladder.avg (pure (.inl i)) J.idx≤1/b-1 := by rw [avg_pure];exact h₀
  have h := hm.least _ (pure_ok _) hh
  rwa [cost,cost,avg_pure,avg_pure] at h
end Sound
end Book

end PL01.Family.Coin.Noise.Compute
