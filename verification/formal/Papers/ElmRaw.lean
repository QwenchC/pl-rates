import Papers.ElmCut
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}

def ang (v h k : ℝ) := v*arctan (v*(h-k)/(1+k*(h*(v*v))))
def len (v h : ℝ) := 1/(1/(v*v)+h*h)
def moment0 (v h k : ℝ) := (ang v h k+len v k*k-len v h*h)/2
def moment1 (v h k : ℝ) := (len v k-len v h)/2
def moment2 (v h k : ℝ) := v^2*(ang v h k-moment0 v h k)
def delta (v h k : ℝ) := ((h-k)*len v k-ang v h k)/2

lemma angle_single (hv : 0<v) (hh : 0≤h) (hk : 0≤k) : Pattern.angle v h k=ang v h k := by
  have e := angle_shift (r:=v*k) (x:=v*h) (by positivity)
  rw [Pattern.angle,ang,e,add_sub_cancel_left]
  ring_nf
lemma sq_len (hv : 0<v) (h : ℝ) : Pattern.reach v h^2=len v h := by
  rw [reach_sq hv,len,sq,sq]

lemma compressed (hv : 0<v) (hh : 0≤h) (hk : 0≤k) :
    m₀ v h k=moment0 v h k ∧ m₁ v h k=moment1 v h k ∧
    m₂ v h k=moment2 v h k ∧ sag v h k=delta v h k := by
  simp only [m₂,m₀,m₁,sag,angle_single hv hh hk,sq_len hv,moment0,moment1,moment2,delta,true_and]

namespace Alpha.Data.Good
variable {Y : Data} (H : Y.Good)
include H

lemma leftA : m₀ Y.W (1/Y.z) Y.s=moment0 Y.W (1/Y.z) Y.s ∧
    m₁ Y.W (1/Y.z) Y.s=moment1 Y.W (1/Y.z) Y.s ∧
    m₂ Y.W (1/Y.z) Y.s=moment2 Y.W (1/Y.z) Y.s ∧
    sag Y.W (1/Y.z) Y.s=delta Y.W (1/Y.z) Y.s :=
  compressed H.W (one_div_pos.mpr H.z).le H.s
lemma leftN : m₀ 1 Y.L Y.alpha=moment0 1 Y.L Y.alpha ∧
    m₁ 1 Y.L Y.alpha=moment1 1 Y.L Y.alpha ∧
    m₂ 1 Y.L Y.alpha=moment2 1 Y.L Y.alpha ∧ sag 1 Y.L Y.alpha=delta 1 Y.L Y.alpha :=
  compressed one_pos H.L0.le H.alpha.le
lemma rightA : m₀ Y.w Y.tau Y.t=moment0 Y.w Y.tau Y.t ∧
    m₁ Y.w Y.tau Y.t=moment1 Y.w Y.tau Y.t ∧
    m₂ Y.w Y.tau Y.t=moment2 Y.w Y.tau Y.t ∧
    sag Y.w Y.tau Y.t=delta Y.w Y.tau Y.t :=
  compressed H.w (H.t.trans H.tau).le H.t.le
lemma rightN : m₀ Y.b Y.l Y.beta=moment0 Y.b Y.l Y.beta ∧
    m₁ Y.b Y.l Y.beta=moment1 Y.b Y.l Y.beta ∧
    m₂ Y.b Y.l Y.beta=moment2 Y.b Y.l Y.beta ∧
    sag Y.b Y.l Y.beta=delta Y.b Y.l Y.beta :=
  compressed H.b H.l0.le H.beta.le
end Alpha.Data.Good

end PL01.Family.TwoQuery.Slate
