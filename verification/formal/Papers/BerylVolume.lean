import Papers.BerylBuffer
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}
namespace Outer
variable {c : ℝ} {J : Finset ℚ} {i : ℚ} {A : Plan}

lemma pocket (hp : 0≤(p:ℝ)) (hi : 0< i) :
    0≤ spread p i ∧ (1+(i:ℝ))*(2*budget p)≤ size p i ∧ 2*bank p≤ size p i := by
  have hn : 0<(i:ℝ) := by exact_mod_cast hi
  have hb : 0≤(bank p:ℝ) := zero_le_one.trans (bank_pos hp)
  have hs := (size_le hp hi).1
  have ht := (spread_le hp hi).1
  refine ⟨?_,?_,?_⟩
  · linarith only [hs,ht,hb,mul_nonneg hn.le hb]
  · linarith only [hs,bank_le hp,mul_le_mul_of_nonneg_left (bank_le hp) hn.le]
  linarith only [hs,mul_nonneg hn.le hb]

variable (F : Part (p:ℝ) J A) (hp : 0≤(p:ℝ)) (hs : 0≤ score p A)
include F hp hs
lemma row (hu : uses J i) (hi : 0< i) :
    |(A.row i).l|≤ spread p i ∧ |(A.row i).p|≤ spread p i ∧
    |(A.row i).r|≤ spread p i ∧ |(A.row i).e|≤ spread p i := by
  obtain ⟨hl,hq,hr,he⟩ := F.row_size hp hs hu hi
  have h₁ := (size_le hp hi).2
  have h₂ := (spread_le hp hi).1
  have h₃ := (pocket hp hi).2.1
  have h₄ : slack p i/(i:ℝ)≤ spread p i :=
    (div_le_div_of_nonneg_right h₁ (by exact_mod_cast hi.le)).trans (by
      have := div_nonneg (hl.1.trans (hl.2.trans h₁)) (show 0≤(i:ℝ) by exact_mod_cast hi.le)
      linarith only [this,(spread_le hp hi).2])
  have hu : β≤7/8 := by rw [β];linarith only [low_a]
  have hx : 0≤ slack p i := hl.1.trans hl.2
  have hm : rowCap p i≤8*size p i := by
    rw [rowCap,div_le_iff₀ (by linarith)]
    linarith only [h₁,mul_le_mul_of_nonneg_left hu (hx.trans h₁)]
  have ht := mul_le_mul_of_nonneg_left hm bp.le
  have hw := mul_le_mul_of_nonneg_right hu (hx.trans h₁)
  simp only [Set.mem_Icc,abs_le] at *
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hl,hq,hr,he,h₁,h₂,h₃,h₄,hm,ht,hw]

lemma turn (hu : uses J i) (hi : i∈Ioo (0:ℚ) 1) :
    |(A.turn i).k|≤ spread p i ∧ |(A.turn i).b|≤ spread p i ∧ |(A.turn i).r|≤ spread p i := by
  obtain ⟨hk,hb,hr⟩ := F.turn_size hp hs hu hi
  have ht : turnCap p≤8*bank p := by
    rw [turnCap,div_le_iff₀ (sub_pos.mpr au)]
    linarith only [bank_le hp,mul_le_mul_of_nonneg_right low_a (zero_le_one.trans (bank_pos hp))]
  have he : turnCap p/(i:ℝ)≤ spread p i := by
    have h : 0<(i:ℝ) := by exact_mod_cast hi.1
    have hf := (pocket hp hi.1).2.2
    have hh : turnCap p≤4*size p i := by linarith only [ht,hf]
    exact (div_le_div_of_nonneg_right hh h.le).trans (by
      rw [mul_div_assoc];exact (spread_le hp hi.1).2)
  have h₀ := (pocket hp hi.1).2.2
  have h₁ := (spread_le hp hi.1).1
  simp only [abs_le,Set.mem_Icc] at *
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [ht,he,h₀,h₁,hk,hb,hr]
end Outer

end PL01.Family.Coin.Noise.Compute
