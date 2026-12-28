import Papers.CragChain
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}
variable {S : Spec} {T : Set Tick} {L R X Y Z : Tick}

def book (S : Spec) (T : Set Tick) (ν : ℝ) :=
  raiseMenu (catalogue S.c S.data (Tick.pt '' T) S.star) ν

lemma prep (G : Chain S T L R) (hL : L.pt=zeroRow S.ell 0 0)
    (hR : R.pt=S.star) (hn : 0<ν) : Prepared (book S T ν) := by
  apply Raw.prepare _ hn
  apply ready S.cp S.valid S.anchor (G.fin.image _).isCompact ⟨R,G.right,hR⟩ ⟨S.ell,L,G.left,hL⟩
  rintro _ ⟨X,hX,rfl⟩
  exact G.safe _ hX

structure Deck where
  S : Spec
  T : Set Tick
  L : Tick
  R : Tick
  chain : Chain S T L R
  far : L.pt=zeroRow S.ell 0 0
  endPt : R.pt=S.star
  ν : ℝ
  np : 0<ν
  ε : ℝ
  ep : 0<ε
  fit : 2*β*S.tol≤(S.strength-1)*ε
  rows : Finset ℚ
  pos : ∀ i∈rows,0< i
  mean : ∀ z≥0,∀ p,(book S T ν).Optimal rows z p → (book S T ν).Ok ε z p

theorem construct (h : Linked S) (hn : 0<ν) (he : 0<ε)
    (ht : 2*β*S.tol≤(S.strength-1)*ε) :
    ∃ D : Deck,D.S=S ∧ D.ν=ν ∧ D.ε=ε := by
  obtain ⟨T,L,R,G,hL,hR⟩ := h
  obtain ⟨b,_,hu⟩ := (prep G hL hR hn).average he
  obtain ⟨s,hs,hw⟩ := hu b le_rfl
  exact ⟨⟨S,T,L,R,G,hL,hR,ν,hn,ε,he,ht,s,fun i hi => (hs i hi).1,
    hw s (Finset.Subset.refl s) hs⟩,rfl,rfl,rfl⟩

theorem small_deck (F : Valid c A) (hc : 0≤c) (he : d^2=A.T) (hb : b∈Ioo (0:ℝ) d)
    (hν : 0<ν) (hε : 0<ε) :
    ∃ D : Deck,D.S.c=c ∧ D.S.data=A ∧ D.S.ell=A.fee+3*ν ∧ D.ν=ν ∧ D.S.goal=b ∧ D.ε=ε := by
  obtain ⟨x,hx,hh⟩ := origin F hc he hb hν
  let t := (x-1)*ε/(2*β)
  have ht : 0< t := div_pos (mul_pos (sub_pos.mpr hx) hε) (mul_pos two_pos bp)
  obtain ⟨S,⟨O⟩,h₀,h₁,h₂,h₃,h₄,h₅⟩ := hh _ ht
  obtain ⟨D,rfl,hv,hr⟩ := construct O.linked hν hε (by
    rw [h₃,h₅];exact (mul_div_cancel₀ _ (mul_pos two_pos bp).ne').le)
  exact ⟨D,h₀,h₁,h₂,hv,h₄,hr⟩

end PL01.Family.Coin.Noise.OracleGame.Ladder
