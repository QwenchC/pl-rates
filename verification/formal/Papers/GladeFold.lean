import Papers.GladeAlign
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

def spread (ρ : ι → ℝ) : D.Id → ℝ
  | some (.inl i) => ρ (F.left.symm i)
  | _ => 0

omit [Fintype κ₀]
lemma extend_sum (ρ : ι → ℝ) (g : D.Id → ℝ) :
    OracleGame.Ladder.avg (F.spread ρ) g=OracleGame.Ladder.avg ρ (fun i => g (D.tip (F.left i))) := by
  simp only [OracleGame.Ladder.avg,Deck.Id,Fintype.sum_option,Fintype.sum_sum_type,spread,zero_mul,sum_const_zero,add_zero,zero_add]
  exact (F.left.sum_comp (fun i => ρ (F.left.symm i)*g (D.tip i))).symm.trans (by simp)
lemma prob (h : Prob ρ) : Prob (F.spread ρ) := by
  refine ⟨?_,?_⟩
  · rintro (_|⟨x|x⟩)
    · exact le_rfl
    · exact h.pos _
    exact le_rfl
  have he := F.extend_sum ρ (fun _ => 1)
  simpa only [h.const,OracleGame.Ladder.avg,mul_one,h.total] using he

omit [Fintype ι] in
lemma full (ρ : ι → ℝ) (i : D.Id) (h : 0<F.spread ρ i) : D.weight i=1 := by
  rcases i with _|⟨x|x⟩
  · exact (lt_irrefl _ h).elim
  · rfl
  exact (lt_irrefl _ h).elim
lemma rad (d e : ℝ) (ρ : ι → ℝ) :
    D.Rbar (F.spread ρ)=OracleGame.Ladder.avg ρ (F.book d e).rad := by
  rw [Deck.Rbar,F.extend_sum]
  simp only [Deck.alt,show ∀ i,D.weight (D.tip i)=1 from fun _ => rfl,one_mul]
  rfl
lemma pay (d e : ℝ) (ρ : ι → ℝ) :
    D.Pbar (F.spread ρ)=OracleGame.Ladder.avg ρ (F.book d e).zprice := by
  rw [Deck.Pbar,F.extend_sum]
  simp only [Deck.rel,Deck.addP,D.tip_idx,mul_zero,add_zero,
    show ∀ i,D.weight (D.tip i)=1 from fun _ => rfl,one_mul]
  rfl
lemma time (d e : ℝ) (ρ : ι → ℝ) :
    D.clock (F.spread ρ)=OracleGame.Ladder.avg ρ (F.book d e).time := F.extend_sum ρ D.time
lemma mean (h : Prob ρ) : D.b₀ (F.spread ρ)=1 :=
  (F.prob h).same (F.full ρ)

lemma ineq (hx : x<1) (i : ι) (ρ : ι → ℝ) (d e : ℝ) :
    (F.book d e).motion x ρ i=(1-x)*
      D.motion (F.spread ρ) (x/(1-x)) (D.tip (F.left i)) := by
  rw [Book.motion,Deck.motion,F.rad d e,Book.zcost]
  change (1-x)*(D.fee (D.tip (F.left i))+D.P (D.tip (F.left i))+
    OracleGame.Ladder.avg ρ (F.book d e).rad*D.R₀ (D.tip (F.left i)))+x*D.time (D.tip (F.left i))=_
  have ht : 0<1-x := sub_pos.mpr hx
  field_simp
end Alignment

end PL01.Family.Coin.Noise.Compute
