import Papers.NoiseForce
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {J K' : Finset ℚ}

namespace Best
variable (G : Best c A)
include G

lemma forced_speed (hc : 0≤c) (hi : 0< i) (hij : i<j) (hj : (j:ℝ)<v₀) :
    (A.turn j).r ≤ (A.turn i).r+√S*((j:ℝ)-i) := by
  have hu : j<1 := by exact_mod_cast hj.trans v_lt
  have h₀ : (i:ℝ)<j := by exact_mod_cast hij
  have h₁ := sub_pos.mpr h₀
  have fj : j∈Ioo (0:ℚ) 1 := ⟨hi.trans hij,hu⟩
  have he := G.step j fj i ⟨hi,hij.trans hu⟩
  rw [G.on_curve hc hi (h₀.trans hj),G.on_curve hc fj.1 hj] at he
  have hh := G.rate j fj
  rw [(G.parameters hc).2.1] at hh
  rw [← sub_le_iff_le_add']
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt spos.le]
  unfold bowl at he
  unfold S at he ⊢
  linear_combination 2*he+2*((j:ℝ)-i)*hh

lemma forced_radius (hc : 0≤c) (hi : 0< i) (hv : (i:ℝ)<v₀) :
    (A.turn i).r=(i:ℝ)*√S := by
  have fi : i∈Ioo (0:ℚ) 1 := ⟨hi,by exact_mod_cast hv.trans v_lt⟩
  have hip : 0<(i:ℝ) := by exact_mod_cast hi
  have ha := ap
  refine le_antisymm ?_ ?_
  · have hm := G.tip i fi
    have hr := G.rate i fi
    rw [(G.parameters hc).2.1] at hr
    rw [G.on_curve hc hi hv,bowl,S] at hm
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt spos.le,S]
    linear_combination 2*hm+2*(i:ℝ)*hr
  have h0 : bowl v₀-a*((A.turn i).r+√S*(v₀-i))^2/2-A.fee≤0 := by
    apply endpoint (f:=fun z => bowl z-a*((A.turn i).r+√S*(z-i))^2/2-A.fee)
      (by unfold bowl;fun_prop) hv
    intro j hj h
    have hij : i<j := by exact_mod_cast hj
    have fj : j∈Ioo (0:ℚ) 1 := ⟨hi.trans hij,by exact_mod_cast h.trans v_lt⟩
    have he := G.floor j fj
    simp only [Plan.bend,G.on_curve hc fj.1 h] at he
    linear_combination he+a/2*pow_le_pow_left₀ (G.rad j fj) (G.forced_speed hc hi hij h) 2
  rw [(G.parameters hc).2.2.1,← vertex,bowl,β] at h0
  have h1 : v₀*√S ≤ (A.turn i).r+√S*(v₀-i) := by
    apply le_of_sq_le_sq _ (add_nonneg (G.rad i fi) (mul_nonneg
      (sqrt_nonneg _) (sub_nonneg.mpr hv.le)))
    rw [mul_pow,sq_sqrt spos.le]
    apply le_of_mul_le_mul_left _ ha
    linarith only [h0]
  linarith only [h1]

lemma forced_rate (hc : 0≤c) (hi : 0< i) (hv : (i:ℝ)<v₀) :
    (A.turn i).b=S*(1-i) := by
  have fi : i∈Ioo (0:ℚ) 1 := ⟨hi,by exact_mod_cast hv.trans v_lt⟩
  have hip : 0<(i:ℝ) := by exact_mod_cast hi
  have ht := G.tip i fi
  rw [G.forced_radius hc hi hv,G.on_curve hc hi hv,mul_pow,sq_sqrt spos.le,bowl] at ht
  apply le_antisymm (le_of_mul_le_mul_left (by linarith only [ht]) hip)
  have he := G.rate i fi
  rw [(G.parameters hc).2.1] at he
  exact he
end Best

end PL01.Family.Coin.Noise
