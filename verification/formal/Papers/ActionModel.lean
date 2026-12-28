import Papers.ActionSector
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}

structure Model (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p ℓ β : ℝ) where
  obj : Split E
  data : obj.Data p ℓ
  low : -1≤ℓ
  hi : ℓ<1
  init : E
  orig : E
  move : obj.Update β init orig
  sec : Sector E
  f : ∀ z,obj.f.f (orig+z)-obj.f.f orig-⟪obj.f.g orig,z⟫-ℓ/2*‖z‖^2=(1-ℓ)*sec.f z
  grad : ∀ z,obj.f.g (orig+z)-obj.f.g orig-ℓ • z=(1-ℓ) • sec.g z

namespace Model
variable (B : Model E p ℓ β)

def F (z : E) := B.obj.F (B.orig+z)
def D := {z : E | B.orig+z∈B.obj.D}
def jump := B.init-B.orig
def X := B.sec.g B.jump
def Y := Q B.sec B.jump
def g0 := B.sec.slope ℓ β B.jump
def sub (z g : E) := B.obj.Sub (B.orig+z) (g-B.obj.f.g (B.orig+z))

lemma anchor : (0:E)∈B.D := by simp [D,B.move.2.1]
lemma target : B.jump∈B.D := by simp [D,jump,B.move.1]
lemma at_zero : B.F 0=B.obj.F B.orig := by simp [F]
lemma at_jump : B.F B.jump=B.obj.F B.init := by simp [F,jump]
lemma nn (z) (hz : z∈B.D) : 0≤B.F z := B.data.nn _ hz
lemma closed : IsClosed {x : E × ℝ | x.1∈B.D ∧ B.F x.1≤x.2} := by
  have hf : Continuous B.obj.f.f := continuous_iff_continuousAt.2
    (fun y => (B.obj.f.grad y).continuousAt)
  have h := B.data.closed.preimage
    (show Continuous (fun u : E × ℝ => (B.orig+u.1,u.2-B.obj.f.f (B.orig+u.1))) by fun_prop)
  simpa only [F,D,Split.F,Split.epi,preimage_ofPred_eq,mem_ofPred_eq,
    le_sub_iff_add_le',add_comm (B.obj.r _)] using h

lemma segment (hx : x∈B.D) (ht : t∈Icc (0:ℝ) 1) : t • x∈B.D := by
  have h := B.data.cvx.1 (show B.orig+x∈B.obj.D from hx) B.move.2.1
    ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)
  rwa [show t • (B.orig+x)+(1-t) • B.orig=B.orig+t • x by module] at h

lemma decomp : B.jump=B.X+B.Y := by simp [X,Y,Q]
lemma slope : B.g0= -(1-β) • B.X+(β-ℓ) • B.Y := by
  unfold g0 Sector.slope X Y Q
  module

lemma e0 : B.g0=B.obj.f.g B.orig+(β • B.jump-B.obj.f.g B.init) := by
  have h := B.grad B.jump
  rw [show B.orig+B.jump=B.init by unfold jump;abel] at h
  rw [g0,Sector.slope,← h]
  module

lemma sub0 : B.sub 0 B.g0 := by
  rw [sub,B.e0,add_zero,add_sub_cancel_left]
  exact B.move.sub B.data.cvx
lemma pl (hz : z∈B.D) (hg : B.sub z g) : 2*p*B.F z≤‖g‖^2 := by
  simpa [F] using B.data.pl _ hz _ hg
lemma pl0 : 2*p*B.F 0≤‖B.g0‖^2 := B.pl B.anchor B.sub0
end Model
end PL01.Family.PG.Action
