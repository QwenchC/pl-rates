import Papers.BankAverage
import Papers.BankRadicand
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Mirror.Weave

open Cert

lemma band {F : Frame p ℓ} (D : F.Spot B.z) (hl : 3/4≤ℓ) : Band (B.z^2) ℓ := by
  refine ⟨sq_pos_of_pos B.run.hz,zp B,hl,B.run.lt,?_⟩
  intro h
  linarith only [D.corner B.run.hz,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr B.run.lt.le)]

structure Node (B : Seed p ℓ β L) (t q y : ℝ) : Prop where
  kind : B.Radial ∨ B.Straight
  ht : t∈B.arcSet
  hq : q=B.z^2
  hy : y=t/B.z
  box : Box q ℓ y

namespace Node
variable (N : Node B t q y)
include N
lemma ty : B.z*y=t := by rw [N.hy];exact Mirror.Weave.arg B t
lemma tz : t+B.z=B.z*(1+y) := by rw [mul_add,mul_one,N.ty,add_comm]
lemma it : |t|<1 := B.run.inside_arc N.ht
lemma we : ww q y=w t := by rw [ww,w,N.hq,← N.ty];ring
lemma ne : Cert.nn q ℓ y=n ℓ t := by rw [Cert.nn,n,N.hq,← N.ty];ring
lemma we' : 1-q=w B.z := by rw [w,N.hq]
lemma ne' : 1-ℓ*q=n ℓ B.z := by rw [n,N.hq]
lemma gz : gamma ℓ B.z*R ℓ B.z=1-q := by rw [N.we',Orbit.gamma_R B.run.lt B.run.right]
lemma rzle : R ℓ B.z≤1-ℓ*q := by
  rw [N.ne',← Cutoff.gs B.run.lt B.run.right]
  exact mul_le_of_le_one_left (npos B.run.lt B.run.right).le (Cutoff.gamma_le B.run.lt B.run.right)
lemma chord' : 1-y^2+y^2*R ℓ B.z≤R ℓ t := by rw [N.hy];exact chord N.ht

lemma gZ : fz q ℓ/pz q ℓ≤gamma ℓ B.z := by
  apply (radical N.box.wzp N.box.nzp (gp B.run.lt B.run.right).le ?_).1
  rw [N.we',N.ne',Mirror.gn B.run.lt B.run.right]

lemma gT : ft q ℓ y/pt q ℓ y≤gamma ℓ t := by
  apply (radical N.box.wp N.box.np (gp B.run.lt N.it).le ?_).1
  rw [N.we,N.ne,Mirror.gn B.run.lt N.it]

lemma gM : gamma ℓ ((t-B.z)/2)≤baseH q ℓ y := by
  have hm := B.run.inside_arc (mid_in N.ht)
  apply (radical N.box.wmp N.box.nmp (gp B.run.lt hm).le ?_).2
  have h1 : 4-q*(y-1)^2=4*w ((t-B.z)/2) := by rw [N.hq,w,← N.ty];ring
  have h2 : 4-ℓ*q*(y-1)^2=4*n ℓ ((t-B.z)/2) := by rw [N.hq,n,← N.ty];ring
  rw [h1,h2,mul_left_comm,Mirror.gn B.run.lt hm]

lemma rT : Cert.nn q ℓ y*(ft q ℓ y/pt q ℓ y)≤R ℓ t := by
  rw [← Cutoff.gs B.run.lt N.it,mul_comm (gamma ℓ t),← N.ne]
  exact mul_le_mul_of_nonneg_left N.gT N.box.np.le

omit N in
lemma head : Mirror.origin B=(1+ℓ*height B)*B.F (-B.z) := by
  unfold Mirror.origin P
  linear_combination -ℓ*height_eq B

end Node

end PL01.Family.PG.Transfer.Seed.Bank
