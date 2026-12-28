import Papers.BerylOffer
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}
namespace Outer
variable {c : ℝ} {J : Finset ℚ} {i : ℚ} {A : Plan}

def bank (p : ℚ) := 100*(1+p)
def stride (p : ℚ) := 100*bank p
noncomputable def size (p i : ℚ) : ℝ :=
  1+(1+(i:ℝ))*(2*bank p)+(i:ℝ)*bank p+
    a*X*((i:ℝ)*p*X+p*√(Y^2+(i:ℝ)^2*X^2))
noncomputable def spread (p i : ℚ) := size p i*((20:ℝ)+4*(↑(1/i:ℚ):ℝ))

lemma bank_pos (hp : 0≤(p:ℝ)) : 1≤(bank p:ℝ) := by rw [bank];push_cast;linarith
lemma bank_le (hp : 0≤(p:ℝ)) : budget p≤bank p := by
  have hc : C≤36 := by linarith only [Price.values.2.1]
  have hb : B≤30 := by linarith only [Price.values.2.2.2.1]
  rw [budget,bank]
  push_cast
  linarith only [hc,hp,mul_le_mul_of_nonneg_left hb hp]

lemma low_a : a≤3/4 := Growth.a_upper

lemma main (hp : 0≤(p:ℝ)) (F : Part (p:ℝ) J A) (hs : 0≤ score p A) :
    |A.root|≤ stride p ∧ |A.T|≤ stride p ∧ |A.fee|≤ stride p ∧
    |A.α|≤ stride p ∧ |A.U|≤ stride p ∧ |A.Xc|≤ stride p := by
  have hg := bank_pos hp
  have hc := bank_le hp
  have hd : scaleT p≤48*bank p := by
    rw [scaleT,κ,one_div,div_inv_eq_mul]
    have hm : M≤6 := by rw [Noise.M]; linarith only [Growth.Wu]
    linarith only [mul_le_mul_of_nonneg_right hc mp.le,
      mul_le_mul_of_nonneg_left hm (show 0≤(bank p:ℝ) by linarith only [hg])]
  have hu : (p:ℝ)≤bank p := by rw [bank];push_cast;linarith
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := F.size hp hs
  rw [stride,Rat.cast_mul,Rat.cast_ofNat]
  simp only [abs_le]
  simp only [Set.mem_Icc] at *
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

lemma size_le (hp : 0≤(p:ℝ)) (hi : 0< i) :
    1+(1+(i:ℝ))*(2*bank p)≤ size p i ∧ slack p i≤ size p i := by
  have hn : 0<(i:ℝ) := by exact_mod_cast hi
  have hx := xp
  have hy := yp
  have ha := ap
  have hb := bank_pos hp
  have ht := bank_le hp
  rw [size,slack]
  refine ⟨?_,?_⟩
  · have : 0≤(bank p:ℝ) := by linarith
    exact (le_add_of_nonneg_right (by positivity : 0≤(i:ℝ)*bank p)).trans (le_add_of_nonneg_right (by positivity))
  linarith only [mul_le_mul_of_nonneg_left ht hn.le,ht,
    mul_nonneg (mul_pos ha hx).le (mul_nonneg hp hy.le)]

lemma spread_le (hp : 0≤(p:ℝ)) (hi : 0< i) :
    1+16*size p i≤ spread p i ∧ 4*(size p i/(i:ℝ))≤ spread p i := by
  have hv : 0<(i:ℝ) := by exact_mod_cast hi
  have hb := bank_pos hp
  have hs : 1≤ size p i := le_trans (le_add_of_nonneg_right (by
    have : 0≤(bank p:ℝ) := by linarith
    positivity)) (size_le hp hi).1
  rw [spread,Rat.cast_div,Rat.cast_one,mul_add, mul_left_comm (size p i) 4,mul_one_div]
  have hr : 0≤ size p i/(i:ℝ) := div_nonneg (by linarith) hv.le
  constructor <;> linarith only [hs,hr]
end Outer

end PL01.Family.Coin.Noise.Compute
