import Papers.SailMoments
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}

def rot (δ f u v x : ℝ) := u*C (δ*f) x+δ*v*S (δ*f) x
def shift (δ f u v x : ℝ) := u*C (δ*f) x+v*S (δ*f) x
def moment (δ f u v w t x : ℝ) :=
  u*w*cc (δ*f) x+(v*w+δ*u*t)*cs (δ*f) x+v*t*ss δ f x
def mean (δ f u v x : ℝ) := u*S (δ*f) x+δ*v*(2*S (δ*f) (x/2)^2)

@[simp] lemma rot_zero (δ f u v : ℝ) : rot δ f u v 0=u := by simp [rot]
@[simp] lemma rot_flat (f u v x : ℝ) : rot 0 f u v x=u := by simp [rot]
@[simp] lemma shift_zero (δ f u v : ℝ) : shift δ f u v 0=u := by simp [shift]
@[simp] lemma shift_flat (f u v x : ℝ) : shift 0 f u v x=u+v*x := by simp [shift]
@[simp] lemma mean_zero (δ f u v : ℝ) : mean δ f u v 0=0 := by simp [mean]
@[simp] lemma mean_flat (f u v x : ℝ) : mean 0 f u v x=u*x := by simp [mean]
@[simp] lemma moment_zero (δ f u v w t : ℝ) : moment δ f u v w t 0=0 := by simp [moment]
@[simp] lemma moment_flat (f u v w t x : ℝ) :
    moment 0 f u v w t x=u*w*x+v*w*(x^2/2) := by simp [moment]

lemma moment_d (hd : 0<δ) (hf : 0<f) (u v w t x : ℝ) :
    HasDerivAt (moment δ f u v w t) (shift δ f u v x*rot δ f w t x) x := by
  convert! (((cc_d (δ*f) x).const_mul (u*w)).add
    ((cs_d (δ*f) x).const_mul (v*w+δ*u*t))).add ((ss_d hd hf x).const_mul (v*t)) using 1
  unfold shift rot
  ring

lemma mean_d (δ f u v x : ℝ) : HasDerivAt (mean δ f u v) (rot δ f u v x) x := by
  have hz := (s_d (δ*f) (x/2)).comp x ((hasDerivAt_id' x).div_const 2)
  convert! ((s_d (δ*f) x).const_mul u).add (((hz.pow 2).const_mul 2).const_mul (δ*v)) using 1
  simp only [Function.comp_apply,rot]
  have e := wave_pair (δ*f) (x/2)
  rw [show 2*(δ*f)*(x/2)=δ*f*x by ring] at e
  change _=x/2*sinc (δ*f*x) at e
  rw [show S (δ*f) x=x*sinc (δ*f*x) from rfl]
  linear_combination -2*δ*v*e

lemma rot_d (δ f u v x : ℝ) : HasDerivAt (rot δ f u v)
    (δ*rot δ f v (-(f^2)*u) x) x := by
  convert! ((c_d (δ*f) x).const_mul u).add ((s_d (δ*f) x).const_mul (δ*v)) using 1
  unfold rot
  ring

end PL01.Family.Coin.Fixed.Core.Saddle
