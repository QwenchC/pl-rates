import Papers.OpalSign
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

def AnalyticField (A : Grid) (V : ℝ → Point A) (I : Set ℝ) :=
  ∀ x∈I,∀ i,AnalyticAt ℝ (fun t => V t i) x

lemma equal_overlap {V W : ℝ → Point A} (hv : AnalyticField A V (Icc a b))
    (hw : AnalyticField A W (Icc s t)) (hm : u∈Icc a b) (hn : u∈Icc s t)
    (he : V =ᶠ[𝓝 u] W) (hy : x∈Icc a b) (hz : x∈Icc s t) : V x=W x := by
  let I := Icc a b∩Icc s t
  have hc : IsPreconnected I := ((convex_Icc a b).inter (convex_Icc s t)).isPreconnected
  funext i
  have hv' : AnalyticOnNhd ℝ (fun u => V u i) I := fun y h => hv y h.1 i
  have hw' : AnalyticOnNhd ℝ (fun u => W u i) I := fun y h => hw y h.2 i
  exact hv'.eqOn_of_preconnected_of_eventuallyEq hw' hc (z₀:=u) ⟨hm,hn⟩
    (he.mono fun t ht => congrFun ht i) (show x∈I from ⟨hy,hz⟩)
lemma Patch.Tested.field (H : D.Tested F) : AnalyticField A (D.branch F) (Icc D.left D.right) :=
  fun _ ht i => H.branch_an (H.domain ht).nh i

namespace Strip
variable {V : ℝ → Point A} {B : Patch A} (H : Strip F P D E)
include H

lemma field : AnalyticField A H.path.choose (Icc D.left E.right) :=
  fun _ ht => (H.path.choose_spec.1 _ ht).an
lemma at_left (hy : x∈Icc D.left E.right) (hx : x∈Icc D.left D.right) :
    H.path.choose x=D.branch F x :=
  equal_overlap H.field H.start.field ⟨le_rfl,H.sorted.le⟩ ⟨le_rfl,H.start.open_ends.le⟩
    H.path.choose_spec.2.1 hy hx
lemma at_right (hy : x∈Icc D.left E.right) (hx : x∈Icc E.left E.right) :
    H.path.choose x=E.branch F x :=
  equal_overlap H.field H.finish.field ⟨H.sorted.le,le_rfl⟩ ⟨H.finish.open_ends.le,le_rfl⟩
    H.path.choose_spec.2.2 hy hx
lemma at_part (K : Strip F P D B) (hy : x∈Icc D.left E.right)
    (he : D.left≤B.left) (hx : x∈Icc B.left B.right) :
    H.path.choose x=B.branch F x := by
  have hu : x∈Icc D.left B.right := ⟨he.trans hx.1,hx.2⟩
  exact (equal_overlap H.field K.field ⟨le_rfl,H.sorted.le⟩ ⟨le_rfl,K.sorted.le⟩
    (H.path.choose_spec.2.1.trans K.path.choose_spec.2.1.symm) hy hu).trans (K.at_right hu hx)
end Strip

end PL01.Family.TwoQuery.Slate
