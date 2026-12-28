import Papers.CedarMeet
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}
variable {D E : Patch A} {F : System} {P : List Rule} {x y b : ℝ}

namespace Patch
def left (D : Patch A) := D.time (-(1/2))
def right (D : Patch A) := D.time (1/2)
def touches (D E : Patch A) := 2*D.mid+D.width+E.width=2*E.mid
lemma touches.eq (h : D.touches E) : D.right=E.left := by
  have hh : 2*(D.mid:ℝ)+D.width+E.width=2*(E.mid:ℝ) := by exact_mod_cast h
  have hu := A.up_real
  unfold right left time center span Grid.real
  field_simp
  linarith
namespace Tested
variable (H : D.Tested F)
include H
lemma open_ends : D.left<D.right := by
  rw [left,right,time,time]
  linarith [H.span_pos]
lemma domain (hx : x∈Set.Icc D.left D.right) : D.core x := by
  rw [core,coord,abs_le,le_div_iff₀ H.span_pos,div_le_iff₀ H.span_pos]
  rw [left,right,time,time] at hx
  constructor <;> linarith [hx.1,hx.2]
lemma join_at (K : E.Tested F) (ht : D.touches E) (hj : D.joint E=true) :
    D.branch F =ᶠ[𝓝 D.right] E.branch F := by
  apply H.join K (H.coord_time _) _ hj
  change E.coord D.right= - (1/2)
  rw [ht.eq]
  exact K.coord_time _
end Tested
end Patch

def Follows (A : Grid) (F : System) (P : List Rule) (v : ℝ → Point A) (x : ℝ) : Prop :=
  ∃ D : Patch A,Verified D F P ∧ D.core x ∧ v =ᶠ[𝓝 x] D.branch F
def FamilyOn (A : Grid) (F : System) (P : List Rule) (x y : ℝ) : Prop :=
  ∃ v : ℝ → Point A,∀ t∈Set.Icc x y,Follows A F P v t

structure Strip (F : System) (P : List Rule) (D E : Patch A) : Prop where
  start : Verified D F P
  finish : Verified E F P
  sorted : D.left<E.right
  path : ∃ v : ℝ → Point A,(∀ t∈Set.Icc D.left E.right,Follows A F P v t) ∧
    v =ᶠ[𝓝 D.left] D.branch F ∧ v =ᶠ[𝓝 E.right] E.branch F
lemma Verified.strip (H : Verified D F P) : Strip F P D D :=
  ⟨H,H,H.open_ends,D.branch F,fun _ hx => ⟨D,H,H.domain hx,EventuallyEq.rfl⟩,
    EventuallyEq.rfl,EventuallyEq.rfl⟩
lemma Strip.family (H : Strip F P D E) : FamilyOn A F P D.left E.right := by
  obtain ⟨v,h,_⟩ := H.path
  exact ⟨v,h⟩
lemma Follows.congr {v w : ℝ → Point A} (H : Follows A F P v x)
    (h : w =ᶠ[𝓝 x] v) : Follows A F P w x := by
  obtain ⟨D,hD,he,hv⟩ := H
  exact ⟨D,hD,he,h.trans hv⟩

end PL01.Family.TwoQuery.Slate
