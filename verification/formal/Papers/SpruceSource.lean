import Papers.SprucePanel
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}
variable {a b c : ℝ} {f g : ℝ → ℝ}

lemma SmoothData.comp {r : ℝ → ℝ} (h : SmoothData F (r p)) (hr : AnalyticAt ℝ r p) :
    SmoothData (F ∘ r) p :=
  ⟨h.value.comp hr,h.step.comp hr,h.point.comp hr,h.big.comp hr,h.small.comp hr⟩

def Same (X Y : Chart) := X.Q=Y.Q ∧ X.decay=Y.decay
lemma Same.of_eq (h : X=Y) : Same X Y := h ▸ ⟨rfl,rfl⟩

structure ReadAt (F : ℝ → Chart) (g : ℝ → ℝ) (e : ℝ) : Prop where
  data : SmoothData F e
  root : (F e).Root
  cost : (F e).a=e^2
  read : (F e).decay=g e
  analytic : AnalyticAt ℝ g e
  pos : 0<g e
  down : deriv g e<0

lemma Panel.by_coord (ha : 0≤a) (hab : a<b) (hb : b≤1)
    (h : ∀ p∈partI a b,ReadAt F g (coordinate p))
    (he : ∀ p∈partI a b,Same (chosen p) (F (coordinate p))) :
    Panel a b (F ∘ coordinate) (g ∘ coordinate) := by
  refine ⟨ha,hab,hb,fun p hp => (h p hp).data.comp (coordinate_an hp.2),
    fun p hp => (h p hp).root,fun p hp =>
      (h p hp).cost.trans (coordinate_sq hp.2.1.le hp.2.2),
    fun p hp => (he p hp).1,fun p hp => (he p hp).2.trans (h p hp).read,
    fun p hp => (h p hp).read,fun p hp => (h p hp).analytic.comp (coordinate_an hp.2),
    fun p hp => (h p hp).pos,?_⟩
  intro p hp
  have hg := h p hp
  rw [deriv_comp p hg.analytic.differentiableAt (coordinate_an hp.2).differentiableAt]
  exact mul_neg_of_neg_of_pos hg.down (coord_up hp.2)

end PL01.Family.TwoQuery.Slate
