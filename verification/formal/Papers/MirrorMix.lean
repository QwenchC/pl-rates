import Papers.MirrorCubes
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ}
namespace Forms
variable {e : ℝ}
def avg (g m : ℝ) :=
  1-(1-g)*(1/3-2*m/15-2*m^2/35-2*m^3/63)
def a1 (g m u x : ℝ) := 2*u*avg g m/(g*(1+x))
def a2 (g m u h : ℝ) := h/2+u*avg g m/g
def aff (ℓ g x u w s : ℝ) :=
  (2*w-u*(3-x))*(1-s)+w*(1-ℓ)*g^2*x/2+w*(1+ℓ*g^2*x)*s

lemma clear_avg (he : 1-ℓ*g^2=e) (hu : 1-g^2=e*x) :
    mix g ℓ=315*e^3*avg g (ℓ*x) := by
  unfold mix avg
  rw [he,hu]
  ring

lemma clear_rate (he : 1-ℓ*g^2=e) (hu : 1-g^2=e*x)
    (hw : (1-ℓ)*g^2=e*y) (ha : a=b*s) :
    rate g ℓ a b=2*e^2*b*aff ℓ g x (e*x) y s := by
  unfold rate aff
  simp only [he,hu,hw,ha,show y*(1-ℓ)*g^2=y*(e*y) by rw [mul_assoc,hw]]
  ring

lemma first_form (he : 1-ℓ*g^2=e) (hu : 1-g^2=e*x)
    (hw : (1-ℓ)*g^2=e*y) (hp : 0<e) (hg : 0<g) (hx : 0≤x)
    (hn : 0≤first g ℓ) :
    0≤aff ℓ g x (e*x) y (a1 g (ℓ*x) (e*x) x) := by
  unfold first at hn
  simp only [he,hu,clear_avg he hu] at hn
  have h : 2*(e*x)*(315*e^3*avg g (ℓ*x)) =
      315*g*e^2*(e+e*x)*a1 g (ℓ*x) (e*x) x := by
    unfold a1
    field_simp
  rw [clear_rate he hu hw h] at hn
  exact nonneg_of_mul_nonneg_right hn (by positivity)

lemma second_form (he : 1-ℓ*g^2=e) (hu : 1-g^2=e*x)
    (hw : (1-ℓ)*g^2=e*y) (hp : 0<e) (hg : 0<g)
    (hn : 0≤ second g ℓ) :
    0≤aff ℓ g x (e*x) y (a2 g (ℓ*x) (e*x) (e*y)) := by
  unfold second at hn
  simp only [he,hu,hw,clear_avg he hu] at hn
  have h : 315*(e*y)*g*e^3+2*(e*x)*(315*e^3*avg g (ℓ*x)) =
      630*g*e^3*a2 g (ℓ*x) (e*x) (e*y) := by
    unfold a2
    field_simp
    ring
  rw [clear_rate he hu hw h] at hn
  exact nonneg_of_mul_nonneg_right hn (by positivity)

end Forms
end PL01.Family.PG.Transfer.Seed.Mirror
