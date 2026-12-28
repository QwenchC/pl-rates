import Papers.BerylConfirm
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}

namespace Probe
abbrev Candidate := Σ n : ℕ, Σ k : ℕ,
  Fin n × (Fin k → ℚ) × ℕ × (Slot (Fin n) (Fin k) → ℚ)
def inspect (c y : ℚ) (C : Candidate) : Bool :=
  if h : ∀ i,0<C.2.2.2.1 i then
    accept ⟨C.2.2.1,C.2.2.2.1,h⟩ c y C.2.2.2.2.1 C.2.2.2.2.2
  else false
def below (c y : ℚ) (n : ℕ) : Bool :=
  ((Encodable.decode n : Option Candidate).map (inspect c y)).getD false

theorem below_iff (hc : 0<(p:ℝ)) :
    (∃ n,below p q n=true) ↔ (q:ℝ)<H p := by
  constructor
  · rintro ⟨n,hn⟩
    unfold below at hn
    cases h : (Encodable.decode n : Option Candidate) with
    | none => simp [h] at hn
    | some c =>
      simp only [h,Option.map_some,Option.getD_some,inspect] at hn
      split at hn
      · exact accept_sound hn
      contradiction
  intro he
  obtain ⟨n,k,J,M,h,hM⟩ := dense hc he
  obtain ⟨a,d,hc⟩ := accept_complete h hM
  let C : Candidate := ⟨n,k,J.far,J.loc,a,d⟩
  refine ⟨Encodable.encode C,?_⟩
  rw [below,Encodable.encodek]
  simpa only [C,Option.map_some,Option.getD_some,inspect,dite_eq_left J.pos] using hc
end Probe

end PL01.Family.Coin.Noise.Compute
