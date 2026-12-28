import Papers.NoiseCurveInitial
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {P : Curve}

namespace Curve
def aLo : ℝ := 70710678118654/100000000000000
def aHi : ℝ := 70710678118655/100000000000000
lemma a_enclose : aLo ≤ a ∧ a ≤ aHi := by
  unfold aLo aHi
  constructor <;> nlinarith only [ap,aa]

def low (P : Curve) (w : ℝ) := P.f w-(1+P.b*w)*P.l w+aLo*P.r w^2/2

structure Rates where
  y : ℝ
  x : ℝ
  y₂ : ℝ
  x₂ : ℝ
  tail : ℝ

def rate (c d : ℝ) := c*a*X/d
structure Safe (D : Rates) (d c u x : ℝ) : Prop where
  iy : rate c d*Y ≤ D.y
  ix : rate c d*x*X ≤ D.x
  iy₂ : D.y₂ ≤ (rate c d*Y)^2
  ix₂ : D.x₂ ≤ (rate c d*X)^2
  final : rate c d*Y*(1-u) ≤ D.tail

def test (P : Curve) (D : Rates) (w : ℝ) := D.y₂+D.x₂*(P.b*w)^2-
    (P.low w-D.y-D.x*(P.b*w))^2
lemma low_le (P : Curve) (w : ℝ) : P.low w≤P.G w := by
  unfold low G
  linear_combination (P.r w)^2/2*a_enclose.1

theorem safe (F : P.Good) (hd : 0<d) (hc : 0≤c) (hu : u^2+x^2≤1)
    {D : Rates} (hs : Safe D d c u x) (he : ∀ w∈Icc (0:ℝ) 1,0≤P.test D w)
    (ht : D.tail ≤ P.low 1) : P.Pays d c u x := by
  have hr : 0≤rate c d := div_nonneg (mul_nonneg (mul_nonneg hc ap.le) xp.le) hd.le
  refine ⟨F,hd,hc,hu,?_,?_⟩
  · intro w hw
    have hb := mul_nonneg F.bp.le hw.1
    have h : D.y+D.x*(P.b*w)-P.low w ≤ rate c d*√(Y^2+(P.b*w)^2*X^2) := by
      apply le_of_sq_le_sq _ (mul_nonneg hr (sqrt_nonneg _))
      rw [mul_pow,sq_sqrt (by positivity)]
      have h1 := he w hw
      unfold test at h1
      linear_combination h1+hs.iy₂+(P.b*w)^2*hs.ix₂
    have hg : rate c d*(Y+P.b*w*x*X-√(Y^2+(P.b*w)^2*X^2)) ≤ P.G w := by
      linear_combination h+hs.iy+(P.b*w)*hs.ix+P.low_le w
    rw [rate,div_mul_eq_mul_div,div_le_iff₀ hd,mul_comm (P.G w)] at hg
    exact hg
  have hx := hs.final.trans (ht.trans (P.low_le 1))
  rw [rate,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hd,mul_comm (P.G 1)] at hx
  exact hx

def base (P : Curve) (h w : ℝ) :=
  (1+P.b*w)*h-P.f w-(P.b*w)*P.e w-P.r w^2/2
def pre (P : Curve) (w : ℝ) := P.r w-(1+P.b*w)
def post (P : Curve) (w : ℝ) :=
  4*((1+aLo)/2)*(P.b*w)*P.base (1-aHi) w-(P.pre w)^2

lemma wall_far (P : Curve) (h w : ℝ) : P.wall h w 0=P.base h w := by
  simp [wall,base]

lemma wall_ok (F : P.Good)
    (h₁ : ∀ w∈Icc (0:ℝ) (1/4),0≤P.base (1-aHi) w)
    (h₂ : ∀ w∈Icc (0:ℝ) (1/4),0≤P.pre w)
    (h₃ : ∀ w∈Icc (1/4:ℝ) 1,0≤P.post w)
    (hw : w∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    0≤P.wall (1-a) w y := by
  have hb := F.bp
  have hx := hw.1
  have h := hy.1
  have e : 0≤P.base (1-aHi) w+P.pre w*y+((1+aLo)/2)*(P.b*w)*y^2 := by
    rcases le_total w (1/4) with hr|hr
    · have ha := h₁ w ⟨hx,hr⟩
      have he := h₂ w ⟨hx,hr⟩
      have hp : 0<aLo := by unfold aLo;norm_num
      positivity
    have hp : 0<aLo := by unfold aLo;norm_num
    have hv : 0<w := by linarith only [hr]
    apply nonneg_of_mul_nonneg_right _ (show 0<4*((1+aLo)/2)*(P.b*w) by positivity)
    have ht := h₃ w ⟨hr,hw.2⟩
    rw [post] at ht
    linear_combination ht+sq_nonneg (P.pre w+2*((1+aLo)/2)*(P.b*w)*y)
  unfold base pre at e
  unfold wall β
  linear_combination e+(1+P.b*w)*a_enclose.2+(P.b*w)*y^2/2*a_enclose.1
end Curve

end PL01.Family.Coin.Noise
