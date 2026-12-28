import Papers.CedarGlue
import Papers.GroveGuide
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000
variable {A : Grid} {D E B C : Patch A} {F : System} {P : List Rule} {x y t s : ℝ}
  {v : ℝ → Point A} {Q : ℝ → Point A → Prop}

lemma agree_at (H : D.Tested F) (K : Follows A F P v x) (hx : D.core x)
    (h : v x=D.branch F x) : v =ᶠ[𝓝 x] D.branch F := by
  obtain ⟨B,hB,hxB,hv⟩ := K
  apply hv.trans
  apply hB.agree H hxB.nh hx.nh
  intro i
  rw [← hv.eq_of_nhds,h]
  exact (H.error hx.nh i).trans_lt (by linarith [H.radius_pos])

lemma match_cell (H : D.Tested F)
    (hr : ∀ s∈Icc D.left D.right,Follows A F P v s)
    (he : v =ᶠ[𝓝 D.left] D.branch F) (ht : t∈Icc D.left D.right) :
    v t=D.branch F t := by
  funext i
  have ha : AnalyticOnNhd ℝ (fun s => v s i) (Icc D.left D.right) :=
    fun s hs => (hr s hs).an _
  have hb : AnalyticOnNhd ℝ (fun s => D.branch F s i) (Icc D.left D.right) :=
    fun s hs => H.branch_an (H.domain hs).nh _
  apply ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_Icc
    (left_mem_Icc.mpr H.open_ends.le) _ ht
  exact he.mono (fun u hu => congrFun hu i)

structure Sweep (F : System) (P : List Rule) (Q : ℝ → Point A → Prop)
    (D E : Patch A) : Prop where
  start : Verified D F P
  finish : Verified E F P
  order : D.left<E.right
  collect : ∀ v : ℝ → Point A, (∀ t∈Icc D.left E.right,Follows A F P v t) →
    v =ᶠ[𝓝 D.left] D.branch F →
    (∀ t∈Icc D.left E.right,Q t (v t)) ∧ v =ᶠ[𝓝 E.right] E.branch F

lemma Sweep.cell (H : Verified D F P)
    (hq : ∀ t, |t|≤1/2 → Q (D.time t) (D.root F t)) : Sweep F P Q D D := by
  refine ⟨H,H,H.open_ends,?_⟩
  intro v hv he
  have ha {t} (ht : t∈Icc D.left D.right) := match_cell H.toTested hv he ht
  have hj := right_mem_Icc.mpr H.open_ends.le
  refine ⟨?_,agree_at H.toTested (hv _ hj) (H.domain hj) (ha hj)⟩
  intro t ht
  have hq' := hq _ (H.domain ht)
  rw [H.time_coord] at hq'
  rw [ha ht]
  exact hq'

end PL01.Family.TwoQuery.Slate.Plane
