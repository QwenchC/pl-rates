import Papers.ReedHorizontal
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}

lemma between (hl : a≤y) (hu : y≤b)
    (ha : 0≤ i+j*a+k*a^2) (hb : 0≤ i+j*b+k*b^2)
    (hm : 0≤2*i+j*(a+b)+2*k*a*b) : 0≤ i+j*y+k*y^2 := by
  obtain ⟨r,hr,er⟩ := Tile.affinely hl hu
  have h := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  rw [←er]
  linear_combination (1-r)^2*ha+r^2*hb+r*(1-r)*hm

lemma signs (hv : 0<v) (hn : 0<r) (hl : g*u≤y*v) (hu : y*r≤g)
    (ha : 0≤2*i*v*v+j*g*(u*v+u*v)+2*k*g^2*u*u)
    (hm : 0≤2*i*v*r+j*g*(u*r+1*v)+2*k*g^2*u*1)
    (hb : 0≤2*i*r*r+j*g*(1*r+1*r)+2*k*g^2*1*1) :
    0≤ i+j*y+k*y^2 := by
  apply between ((div_le_iff₀ hv).mpr hl) ((le_div_iff₀ hn).mpr hu)
  · apply le_of_mul_le_mul_left _ (show 0<2*v*v by positivity)
    rw [mul_zero]
    convert! ha using 1
    field_simp
    ring
  · apply le_of_mul_le_mul_left _ (show 0<2*r*r by positivity)
    rw [mul_zero]
    convert! hb using 1
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (mul_pos hv hn)
  rw [mul_zero]
  convert! hm using 1
  field_simp

lemma Three.collapse (H : Three q ℓ x a b m u) (hv : 0<bl q ℓ x)
    (hn : 0<1-ℓ*q*x^2)
    (hl : core q ℓ x m u*(2*(1-q))≤(m+q)*s*bl q ℓ x)
    (hu : (m+q)*s*(1-ℓ*q*x^2)≤core q ℓ x m u) :
    0≤left q ℓ x a b m u+cross q ℓ x a b m u*((m+q)*s)+
      right q ℓ x a b m*((m+q)*s)^2 :=
  signs hv hn hl hu H.ll H.lr H.rr

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
