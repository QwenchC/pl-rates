import Papers.NoiseRadius
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {J K' : Finset ℚ}

def coeff (j : ℝ) := a*X*(Y+j*x₀*X-√(Y^2+j^2*X^2))
def cost (j v : ℝ) := S*((1+j)*(1-a-v)+β*j*v^2+v^2/(4*(1-β)))

lemma young (x v : ℝ) :
    v*√S*x≤(1-β)*x^2+S*(v^2/(4*(1-β))) := by
  have hb : 0<1-β := by rw [β];linarith only [au]
  have h : (v*√S)^2 = S*v^2 := by rw [mul_pow,sq_sqrt spos.le,mul_comm]
  rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linear_combination sq_nonneg (2*(1-β)*x-v*√S)+h

theorem Best.one_price (G : Best c A) (hc : 0≤c) (hj : 0<j) (hi : 0< i) (hv : (i:ℝ)<v₀) :
    c*coeff j ≤ cost j i := by
  have hx := G.source i ⟨hi,by exact_mod_cast hv.trans v_lt⟩ j hj
  have ht := G.goal j hj
  obtain ⟨_,_,hf,hα,_⟩ := G.parameters hc
  simp only [Cross,Plan.bend,sub_zero,G.on_curve hc hi hv,G.forced_radius hc hi hv,hf,bowl,
    mul_pow,sq_sqrt spos.le] at hx
  rw [Target,(G.disk_exact hc).2,hα] at ht
  have hp : 0<(j:ℝ) := by exact_mod_cast hj
  have hh := young (A.row j).r (i:ℝ)
  have e := G.pos j hj
  unfold coeff cost
  unfold β at ht hx hh ⊢
  linear_combination ht+hx+hh+(1+(j:ℝ))*e.1+(1+(j:ℝ))*(j:ℝ)*e.2.2

end PL01.Family.Coin.Noise
