import Papers.PetalTrack
import Papers.PetalTurn
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

def g₀ := point 1 0 0
def g₁ (x y : ℝ) := point x y 0
def g₂ (z : ℝ) := point 0 0 z
def pole (k z : ℝ) := point 1 k (1/z)
def stem (k z V : ℝ) := V • pole k z
def tip₀ := point (-1) 0 0
def tip₁ (d x y : ℝ) := point (-(1+d)-x) (-y) 0

lemma dot (P D : Space) : ⟪P,D⟫=P 0*D 0+P 1*D 1+P 2*D 2 := by
  simp only [PiLp.inner_apply,Fin.sum_univ_succ,Real.inner_apply]
  ring_nf
  rfl
@[simp] lemma dot₀ (P : Space) : ⟪g₀,P⟫=P 0 := by rw [dot];simp [g₀,point]
@[simp] lemma dot₁ (x y : ℝ) (P : Space) : ⟪g₁ x y,P⟫=x*P 0+y*P 1 := by rw [dot];simp [g₁,point]
@[simp] lemma dot₂ (z : ℝ) (P : Space) : ⟪g₂ z,P⟫=z*P 2 := by rw [dot];simp [g₂,point]
lemma dot_point (x y z a b c : ℝ) : ⟪point x y z,point a b c⟫=x*a+y*b+z*c := dot _ _

structure Hub (x y z k V : ℝ) : Prop where
  pos : 0<y
  height : 0<z
  nn : 0≤k
  cent : x+y*k=1
  depth : 0<V
  radius : 1/V^2=1+k^2+1/z^2
namespace Hub
variable (H : Hub x y z k V)
include H
lemma norm : ‖stem k z V‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,stem,real_inner_smul_left,real_inner_smul_right,
    pole,dot_point]
  have he : 1*1+k*k+1/z*(1/z)=1/V^2 := by rw [H.radius];ring
  rw [he]
  have hv := H.depth
  field_simp
omit H in
lemma own (k z V : ℝ) : ⟪g₀,stem k z V⟫=V := by simp [stem,pole,point]
lemma pair : ⟪g₁ x y,stem k z V⟫=V := by
  rw [stem,real_inner_smul_right,dot₁]
  change V*(x*1+y*k)=V
  rw [mul_one,H.cent,mul_one]
lemma high : ⟪g₂ z,stem k z V⟫=V := by
  rw [stem,real_inner_smul_right,dot₂]
  change V*(z*(1/z))=V
  have hz := H.height
  field_simp
lemma small : x≤1 := by linarith [H.cent,mul_nonneg H.pos.le H.nn]
end Hub

structure First (x y z R F₀ F₂ : ℝ) (T : ℝ → Space) : Prop where
  run : Run T 0 R
  own : Limit T R g₀ 0
  next : Limit T R (g₁ x y) F₀
  last : Limit T R (g₂ z) F₂
structure Second (x y z r J₀ J₂ : ℝ) (T : ℝ → Space) : Prop where
  run : Run T 0 r
  prev : Limit T r g₀ J₀
  own : Limit T r (g₁ x y) 0
  last : Limit T r (g₂ z) J₂

lemma Hub.straight₀ (H : Hub x y z k V) (hr : R∈Icc 0 V) :
    First x y z R 0 0 (fun _ => stem k z V) :=
  ⟨line_run H.norm hr.1,line_cost (hr.2.trans_eq (Hub.own _ _ _).symm),
    line_cost (hr.2.trans_eq H.pair.symm),line_cost (hr.2.trans_eq H.high.symm)⟩
lemma Hub.straight₁ (H : Hub x y z k V) (hr : r∈Icc 0 V) :
    Second x y z r 0 0 (fun _ => stem k z V) :=
  ⟨line_run H.norm hr.1,line_cost (hr.2.trans_eq (Hub.own _ _ _).symm),
    line_cost (hr.2.trans_eq H.pair.symm),line_cost (hr.2.trans_eq H.high.symm)⟩

end PL01.Family.TwoQuery.Pattern
