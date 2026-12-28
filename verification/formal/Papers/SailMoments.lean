import Papers.SailWave
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}

/-- Primitives of C², CS, δS², respectively. -/
def cc (a x : ℝ) := (x+C a x*S a x)/2
def cs (a x : ℝ) := S a x^2/2
def ss (δ f x : ℝ) := x^2*tail (2*(δ*f)*x)/f

lemma cc_d (a x : ℝ) : HasDerivAt (cc a) (C a x^2) x := by
  convert! ((hasDerivAt_id' x).add ((c_d a x).mul (s_d a x))).div_const 2 using 1
  linear_combination wave_sq a x/2

lemma cs_d (a x : ℝ) : HasDerivAt (cs a) (C a x*S a x) x := by
  convert! ((s_d a x).pow 2).div_const 2 using 1
  ring

lemma ss_eq (hd : 0<δ) (hf : 0<f) :
    ss δ f x=δ*(x-C (δ*f) x*S (δ*f) x)/(2*(δ*f)^2) := by
  rw [ss,wave_pair]
  have h := tail_mul (2*(δ*f)*x)
  generalize tail (2*(δ*f)*x)=u at h ⊢
  generalize sinc (2*(δ*f)*x)=v at h ⊢
  field_simp
  linear_combination x*h

lemma ss_d (hd : 0<δ) (hf : 0<f) (x : ℝ) :
    HasDerivAt (ss δ f) (δ*S (δ*f) x^2) x := by
  have e : ss δ f=fun y => δ*(y-C (δ*f) y*S (δ*f) y)/(2*(δ*f)^2) :=
    funext fun _ => ss_eq hd hf
  rw [e]
  convert! (((hasDerivAt_id' x).sub
    ((c_d (δ*f) x).mul (s_d (δ*f) x))).const_mul δ).div_const (2*(δ*f)^2) using 1
  field_simp
  linear_combination wave_sq (δ*f) x

@[simp] lemma cc_zero (a : ℝ) : cc a 0=0 := by simp [cc]
@[simp] lemma cs_zero (a : ℝ) : cs a 0=0 := by simp [cs]
@[simp] lemma ss_zero (δ f : ℝ) : ss δ f 0=0 := by simp [ss]
@[simp] lemma cc_flat (x : ℝ) : cc 0 x=x := by simp [cc]
@[simp] lemma cs_flat (x : ℝ) : cs 0 x=x^2/2 := by simp [cs]
@[simp] lemma ss_flat (f x : ℝ) : ss 0 f x=0 := by simp [ss]

end PL01.Family.Coin.Fixed.Core.Saddle
