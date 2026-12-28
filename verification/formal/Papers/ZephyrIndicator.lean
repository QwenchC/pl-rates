import Papers.ZephyrGlobal
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}

variable {X : Chart} {p : ℝ}
def gauge (X : Chart) (z : ℝ) :=
  (X.qU+X.C*X.inv+2*X.y^2)*(X.a+1+X.a*z^2)-
    (X.a+X.R2)*(X.qU*4*(1+z^2))
def gain := Profile.gain objective
def factor (X : Chart) (z : ℝ) :=
  X.inv*(X.a+X.R2)*(X.a+1+X.a*z^2)/(1+X.a)^2*z^4
lemma factor_pos (H : X.Root) (hz : 0< t) : 0<factor X t := by
  have h := H.inv_gt
  have ha := H.pos
  have hp : 0≤X.R2 := (sq_nonneg X.R).trans_eq H.Rsq
  unfold factor
  positivity

lemma gain_diff (hp : p∈Ioo (0:ℝ) 1) : DifferentiableAt ℝ gain p :=
  (Profile.gain_identity hp (slope hp)).1

lemma convert_denom (hp : p∈Ioo (0:ℝ) 1) (ha : X.a=odds p) (z : ℝ) :
    (1-p)*(1+p*z^2)=(X.a+1+X.a*z^2)/(1+X.a)^2 := by
  have h := sub_pos.mpr hp.2
  rw [ha,odds,show 1+p/(1-p)=1/(1-p) by field_simp;ring]
  field_simp
  ring

lemma transfer (H : X.Root) (hp : p∈Ioo (0:ℝ) 1) (ha : X.a=odds p)
    (hq : objective p=X.Q) (hd : decay p=X.decay) :
    gauge X (Profile.root p)=factor X (Profile.root p)*deriv gain p := by
  have hi := (Profile.gain_identity hp (slope hp)).2
  rw [convert_denom hp ha,hd,hq,H.decay_energy,H.z2] at hi
  rw [factor,gain,mul_assoc (_ / _) (_^4) (deriv _ _),hi,gauge,Chart.Q]
  have h := H.inv_gt
  have hu := H.pos
  have hR : 0≤X.R2 := (sq_nonneg X.R).trans_eq H.Rsq
  field_simp

end PL01.Family.TwoQuery.Slate.Profit
