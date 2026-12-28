import Papers.BerylVolume
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}
namespace Outer
variable {c : ℝ} {J : Finset ℚ} {i : ℚ} {A : Plan}

def pick (J : Finset ℚ) := insert (1/2:ℚ) J
lemma mem {i : ℚ} : i∈pick J ↔ uses J i := mem_insert

abbrev Bank (J : Finset ℚ) := Fin 6 ⊕ (↥(pick J) × Fin 7)
abbrev Sign (J : Finset ℚ) := Empty ⊕ Bank J
noncomputable def atBank (p : ℚ) (v : Bank J → ℝ) (i : Fin 6) :=
  (stride p:ℝ)*(2*v (.inl i)-1)
noncomputable def atIndex (p : ℚ) (v : Bank J → ℝ) (i : ℚ) (j : Fin 7) :=
  if h : i∈pick J then spread p i*(2*v (.inr (⟨i,h⟩,j))-1) else 0

noncomputable def model (p : ℚ) (v : Bank J → ℝ) : Plan :=
  ⟨atBank p v 0,atBank p v 1,atBank p v 2,atBank p v 3,atBank p v 4,atBank p v 5,
    fun i => ⟨atIndex p v i 0,atIndex p v i 1,atIndex p v i 2,atIndex p v i 3⟩,
    fun i => ⟨atIndex p v i 4,atIndex p v i 5,atIndex p v i 6⟩⟩

lemma fill {x y : ℝ} (h : |x|≤y) :
    ∃ t∈Set.Icc (0:ℝ) 1,y*(2*t-1)=x := by
  have h₀ := (abs_nonneg _).trans h
  have hl := abs_le.mp h
  rcases h₀.eq_or_lt with he|he
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith only [he,hl]⟩
  refine ⟨(x+y)/(2*y),⟨div_nonneg (by linarith only [hl]) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith only [hl])⟩,by field_simp;ring⟩

noncomputable def globalAt (A : Plan) : Fin 6 → ℝ := ![A.root,A.T,A.fee,A.α,A.U,A.Xc]
noncomputable def localAt (A : Plan) (i : ℚ) : Fin 7 → ℝ :=
  ![(A.row i).l,(A.row i).p,(A.row i).r,(A.row i).e,(A.turn i).k,(A.turn i).b,(A.turn i).r]

variable (F : Part (p:ℝ) J A) (hp : 0≤(p:ℝ)) (hs : 0≤ score p A)
include F hp hs

lemma base_exists (n : Fin 6) :
    ∃ t∈Set.Icc (0:ℝ) 1,(stride p:ℝ)*(2*t-1)=globalAt A n := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := main hp F hs
  apply fill
  fin_cases n <;> first | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅ | exact h₆

lemma coord_exists (i : ↥(pick J)) (n : Fin 7) :
    ∃ t∈Set.Icc (0:ℝ) 1, (0< i.val → (n.val<4 ∨ i.val<1) →
      spread p i.val*(2*t-1)=localAt A i.val n) := by
  by_cases hc : 0< i.val ∧ (n.val<4 ∨ i.val<1)
  · have h : |localAt A i.val n|≤ spread p i.val := by
      have hu := mem.mp i.property
      obtain ⟨h₁,h₂,h₃,h₄⟩ := row F hp hs hu hc.1
      by_cases he : i.val<1
      · obtain ⟨h₅,h₆,h₇⟩ := turn F hp hs hu ⟨hc.1,he⟩
        fin_cases n <;> first | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅ | exact h₆ | exact h₇
      have hn := hc.2.resolve_right he
      fin_cases n <;> first | exact h₁ | exact h₂ | exact h₃ | exact h₄ | norm_num at hn
    obtain ⟨t,ht,hh⟩ := fill h
    exact ⟨t,ht,fun _ _ => hh⟩
  exact ⟨0,⟨le_rfl,zero_le_one⟩,fun hi h => (hc ⟨hi,h⟩).elim⟩
end Outer

end PL01.Family.Coin.Noise.Compute
