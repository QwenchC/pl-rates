import Papers.ValeJoint
open Real Set Filter Finset
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Ladder
variable {ι κ₀ : Type} [Fintype ι] [Fintype κ₀]
variable {f g ρ q v w u : ι → ℝ} {x y z c d b r s t e u₀' ℓ α m₁ : ℝ}

def pair (t : ℝ) (ρ q : ι → ℝ) (i : ι) := (1-t)*ρ i+t*q i

lemma mix_ok (h : Prob ρ) (k : Prob q) (ht : t∈Icc (0:ℝ) 1) :
    Prob (pair t ρ q) :=
  convex_stdSimplex ℝ ι h k (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

lemma avg_mix (t : ℝ) (ρ q f : ι → ℝ) :
    OracleGame.Ladder.avg (pair t ρ q) f=(1-t)*OracleGame.Ladder.avg ρ f+t*OracleGame.Ladder.avg q f := by
  simp only [OracleGame.Ladder.avg,pair,add_mul,mul_assoc,sum_add_distrib,mul_sum]

open scoped Classical
def pure (i : ι) (j : ι) : ℝ := if i=j then 1 else 0
lemma pure_ok (i : ι) : Prob (pure i) :=
  ⟨fun j => by unfold pure;split <;> norm_num,by simp [pure]⟩
@[simp] lemma avg_pure (i : ι) (f : ι → ℝ) : OracleGame.Ladder.avg (pure i) f=f i := by simp [OracleGame.Ladder.avg,pure]

def cost (f v : ι → ℝ) (t : ℝ) (q : ι → ℝ) := OracleGame.Ladder.avg q f+t*(OracleGame.Ladder.avg q v)^2/2
def linear (f v : ι → ℝ) (t : ℝ) (ρ : ι → ℝ) (i : ι) :=
  f i+t*OracleGame.Ladder.avg ρ v*v i

structure Solves (f v w : ι → ℝ) (t x : ℝ) (ρ : ι → ℝ) : Prop where
  prob : Prob ρ
  bound : OracleGame.Ladder.avg ρ w≤x
  least : ∀ q,Prob q → OracleGame.Ladder.avg q w≤x → cost f v t ρ ≤ cost f v t q

lemma attainable (f v w : ι → ℝ) (t x : ℝ) {i : ι} (hi : w i≤x) :
    ∃ ρ,Solves f v w t x ρ := by
  have hc : IsCompact (stdSimplex ℝ ι ∩ {q | OracleGame.Ladder.avg q w≤x}) :=
    (isCompact_stdSimplex ℝ ι).inter_right (isClosed_le (Deck.avg_lim w) continuous_const)
  have he : Continuous (cost f v t) := by unfold cost OracleGame.Ladder.avg;fun_prop
  obtain ⟨ρ,⟨h,h₀⟩,hm⟩ := hc.exists_isMinOn
    ⟨pure i,pure_ok i,by simp [hi]⟩ he.continuousOn
  exact ⟨ρ,h,h₀,fun _ hq hb => hm ⟨hq,hb⟩⟩

end PL01.Family.Coin.Noise.Compute
