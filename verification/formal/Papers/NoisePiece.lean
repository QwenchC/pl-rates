import Papers.NoiseSurrogate
import Papers.SignPlots
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {P : Curve}

namespace Curve
open BoxProof
def Pass (f : ℝ → ℝ) (x y : ℝ) := ∀ t∈Icc x y,0≤f t
lemma append {f : ℝ → ℝ} (l : Pass f x y) (r : Pass f y z) : Pass f x z := by
  intro t ht
  rcases le_total t y with e|e
  · exact l t ⟨ht.1,e⟩
  exact r t ⟨e,ht.2⟩

def radix : Radix := ⟨480,10,1⟩
lemma piece {f : ℝ → ℝ} {g : BoxProof.Plot} (hf : Continuous f)
    (hg : g.OK radix) (hy : 0<y) (hz : x+y=z)
    (he : ∀ t u v : ℝ,g.val (t,u,v)=f (x+y*t)) : Pass f x z := by
  intro t ht
  have h : (t-x)/y∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hy.le,(div_le_iff₀ hy).mpr (by linarith only [hz,ht.2])⟩
  have h0 : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h1 := PG.Polys.closed hg (F:=fun t _ _ => f (x+y*t)) he h h0 h0 (by fun_prop)
  rwa [mul_div_cancel₀ _ hy.ne',add_sub_cancel] at h1

lemma quad_pos {a b c d e : ℝ} (h₁ : 0≤a-d^2/2)
    (h₂ : 0≤a+b-(d+e)^2/2) (h₃ : 0≤a+c-(d+e)^2/2) (h₄ : 0≤a+b+c-(d+2*e)^2/2)
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    0≤a+b*x+c*y-(d+e*(x+y))^2/2 := by
  have hu := sub_nonneg.mpr hx.2
  have hv := sub_nonneg.mpr hy.2
  have h0 := hx.1
  have h1 := hy.1
  linear_combination (1-x)*(1-y)*h₁+x*(1-y)*h₂+(1-x)*y*h₃+x*y*h₄+
    e^2/2*x*hu+e^2/2*y*hv
end Curve

end PL01.Family.Coin.Noise
