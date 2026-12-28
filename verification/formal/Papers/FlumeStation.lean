import Papers.FlumeStep
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean Micro
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open Finset
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}

namespace Deck
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}

structure Station (ρ : D.Id → ℝ) where
  S : ℝ*
  G : ℝ*
  cost : ℝ*
  adj : D.Id → ℝ*
  sp : 0<S
  near : Near S 0
  prob : Prob ρ
  law : ∀ i,Near (adj i) (D.curve ρ i)
  minor : ∀ i,cost≤((D.weight i:ℝ*)-S*D.time i/M)*G+adj i
  hit : ∀ i,0<ρ i → cost=((D.weight i:ℝ*)-S*D.time i/M)*G+adj i

namespace Station
variable (F : Station ρ)
def factor (i : D.Id) := (D.weight i:ℝ*)-F.S*D.time i/M
def tilt := -(F.S*F.G)/M
lemma factor_near (i : D.Id) : Near (F.factor i) (D.weight i) := by
  apply (const (D.weight i)).minus
  exact (((const (D.time i)).lim.small F.near).div (const M) mp.ne').reval (zero_div _)

lemma sub_cap (hi : 0<ρ I) (j : D.Id) (hh : D.weight j<D.weight I) :
    ∃ Y : ℝ*,Lim Y ∧ F.G≤Y := by
  have e := (F.factor_near I).sub (F.factor_near j)
  have hp := sub_pos.mpr hh
  refine ⟨_,(((F.law j).sub (F.law I)).div e hp.ne').lim,?_⟩
  rw [le_div_iff₀' (e.pos hp)]
  have he : F.factor I*F.G+F.adj I≤F.factor j*F.G+F.adj j :=
    (F.hit I hi).symm.trans_le (F.minor j)
  linarith only [he]

lemma add_cap (hi : 0<ρ I) (j : D.Id) (hh : D.weight I<D.weight j) :
    ∃ Y : ℝ*,Lim Y ∧ Y≤F.G := by
  have e := (F.factor_near j).sub (F.factor_near I)
  have hp := sub_pos.mpr hh
  refine ⟨_,(((F.law I).sub (F.law j)).div e hp.ne').lim,?_⟩
  rw [div_le_iff₀' (e.pos hp)]
  have he : F.factor I*F.G+F.adj I≤F.factor j*F.G+F.adj j :=
    (F.hit I hi).symm.trans_le (F.minor j)
  linarith only [he]

lemma high (hb : 0<D.b₀ ρ) : ∃ Y : ℝ*,Lim Y ∧ F.G≤Y := by
  have he : ∃ i,0<ρ i ∧ 0<D.weight i := by
    by_contra! h
    exact hb.not_ge (F.prob.le h)
  obtain ⟨i,hi,ht⟩ := he
  exact F.sub_cap hi D.head ht

lemma middle (hb : D.b₀ ρ∈Ioo (0:ℝ) 1) : Lim F.G := by
  obtain ⟨U,hu,e⟩ := F.high hb.1
  have h : ∃ i,0<ρ i ∧ D.weight i<1 := by
    by_contra! h
    exact hb.2.not_ge (F.prob.ge h)
  obtain ⟨i,hi,ht⟩ := h
  obtain ⟨V,hv,f⟩ := F.add_cap hi D.last ht
  exact hv.between hu f e
end Station
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
