import Papers.ContactNode
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

lemma Node.fee_scale (N : Node) (p ℓ k c : ℝ) {σ : ℝ} (hs : σ^2=1) :
    (N.scale c σ).fee p ℓ k=c^2*N.fee p ℓ k := by
  have h1 : (N.scale c σ).Z=σ*c*N.Z := by simp only [Node.Z,Node.scale];ring
  simp only [Node.fee,h1]
  simp only [Node.scale,mul_pow,hs,one_mul]
  linear_combination c^2*N.Z*N.x*hs

inductive Readout
  | horiz
  | vert
  | mass
  | cost

namespace Readout
variable (i : Readout)

def val (p ℓ k : ℝ) (N : Node) : ℝ :=
  match i with
  | horiz => N.Z
  | vert => N.U ℓ
  | mass => N.W ℓ
  | cost => N.fee p ℓ k

def vel (p ℓ : ℝ) (N : Node) : ℝ :=
  match i with
  | horiz => -(1-p)*N.a
  | vert => 1-p*Fan.theta N.a (N.r ℓ)
  | mass => p*N.r ℓ
  | cost => (1-p)*N.proj

def jac (c σ : ℝ) : ℝ :=
  match i with
  | horiz => σ
  | vert => 1
  | mass => 1
  | cost => c

lemma q_zero (p ℓ k : ℝ) : i.val p ℓ k Node.origin=0 := by
  cases i <;> simp [val,Node.origin,Node.Z,Node.U,Node.W,Node.fee]

lemma val_scale (p ℓ k c : ℝ) {σ : ℝ} (hs : σ^2=1) (N : Node) :
    i.val p ℓ k (N.scale c σ)=c*i.jac c σ*i.val p ℓ k N := by
  cases i
  · simp only [val,jac,Node.Z,Node.scale];ring
  · simp only [val,jac,Node.U,N.rad ℓ c hs]
    simp only [Fan.theta,Node.scale,mul_pow,hs]
    ring
  · simp only [val,jac,Node.W,N.rad ℓ c hs]
    simp only [Node.scale];ring
  simp only [val,jac,N.fee_scale p ℓ k c hs,sq]

lemma vel_scale (p ℓ c : ℝ) {σ : ℝ} (hs : σ^2=1) (N : Node) :
    i.vel p ℓ (N.scale c σ)=i.jac c σ*i.vel p ℓ N := by
  cases i
  · simp only [vel,jac,Node.scale];ring
  · simp only [vel,jac,N.rad ℓ c hs]
    simp only [Fan.theta,Node.scale,mul_pow,hs,one_mul]
  · simp only [vel,jac,N.rad ℓ c hs,one_mul]
  simp only [vel,jac,Node.proj,Node.scale]
  linear_combination -(1-p)*c*N.a*N.x*hs

lemma bounded (c : ℝ) {σ : ℝ} (hs : σ^2=1) (hc : |c|≤1) :
    |i.jac c σ|≤1 := by
  cases i <;> simp [jac,hc]
  exact (abs_le.mpr ⟨by nlinarith,by nlinarith⟩)
end Readout
end PL01.Family.PG.Transfer
