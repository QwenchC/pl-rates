import Papers.ReedPolar
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}

def mass (q ℓ x a b y s : ℝ) :=
  (1-q*x^2)*a*y+s*(b*(1-ℓ*q*x^2)-ℓ*x*(1-q*x^2)*a)
def pair (q x a b m s : ℝ) :=
  q*(b+x*a)+m*(a+q*x*b)-m*(1-q*x^2)*a*s
def cost (q x a b c s : ℝ) := q*(b+x*a)/(a*(c-s))
def gain (q x a b m s : ℝ) := m*(a+q*x*b)/(a*(1+m*x*s))

set_option maxHeartbeats 2400000
lemma unpack (hd : 0< m+q) (he : (m+q)*y=1-ℓ-u)
    (h : 0≤left q ℓ x a b m u+cross q ℓ x a b m u*((m+q)*s)+
      right q ℓ x a b m*((m+q)*s)^2) :
    (1-ℓ)*(1-q*x^2)*a^2*(1-s)*(1+m*x*s)≤ mass q ℓ x a b y s*pair q x a b m s := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  unfold mass pair
  unfold left cross right at h
  linear_combination h-(m+q)*(1-q*x^2)*a*(q*(b+x*a)+m*(a+q*x*b)-m*(1-q*x^2)*a*s)*he

lemma pair_eq (ha : 0<a) (hs : s<1) (hn : 0<1+m*x*s) :
    pair q x a b m s=a*(1-s)*(1+m*x*s)*(cost q x a b 1 s+gain q x a b m s) := by
  have := sub_pos.mpr hs
  unfold pair cost gain
  generalize hg : (1+m*x*s)=g at *
  field_simp
  rw [←hg]
  ring

lemma cost_le (ha : 0<a) (hs : s<c) (hc : c≤1) (hq : 0≤q) (hx : 0≤x) (hb : 0≤b) :
    cost q x a b 1 s≤cost q x a b c s := by
  apply div_le_div_of_nonneg_left (by positivity) (mul_pos ha (sub_pos.mpr hs))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hc s) ha.le

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
