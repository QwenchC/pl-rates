import Papers.Guide
/-! Paper III. A single continuous family suffices, with no change of the initial reply
at the join. In fact the clipped ordinate can also be used *above* the join. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.TwoQuery.Planar
open Interp
variable {a b p z x y h R r w v t u q k : ℝ} {X Y : ℝ → Space}

variable {V : ℝ} {κ : ℝ → ℝ}


namespace Front
variable (L : Front a R V X κ)
include L

lemma usable (B : Base a R r h x y z w X Y)
    (hz : 0 ≤ z) (hr : r ≤ v) (hv : v ∈ Icc 0 R)
    (same : ∀ t ∈ Icc 0 r,Y t 2=X t 2-X r 2)
    (hy : 0 ≤ u) (hu : u=0 ∨ u ≤ room a R X κ v) :
    covered a R z w (rise a R v (κ v) u) := by
  refine ⟨v,1-κ v*u,u,X,follow X a R v u,B.Rpos,hv.1,?_,B.tipX,?_,B.fst,?_,?_,?_⟩
  · rcases eq_or_ne u 0 with h'|h'
    · right;simp [h']
    exact Or.inl h'
  · unfold follow
    rw [sub_self,zero_add,show -(cost a R-cost a v)-1=
      -rise a R v (κ v) u-(1-κ v*u) by unfold rise;ring]
  · intro t ht s hs
    unfold follow
    rw [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
    exact B.fst t ⟨ht.1,ht.2.trans hv.2⟩ s ⟨hs.1,hs.2.trans hv.2⟩
  · intro t ht
    obtain ⟨h0,_,h2⟩ := good_iff.mp (B.capX t ht)
    exact good_iff.mpr ⟨h0,L.new_cut ht hv h0 hy hu,h2⟩
  intro t ht
  exact good_iff.mpr ⟨L.height ht hv,L.own_cut ht hv hy,L.third B hz hr hv same ht⟩

theorem prelude (B : Base a R r (rise a R r (κ r) y) (1-κ r*y) y z w X Y)
    (hr : r ≤ R) (hy : 0<y) (hz : 0 ≤ z)
    (same : ∀ t ∈ Icc 0 r,Y t 2=X t 2-X r 2) :
    ∀ u ≤ rise a R r (κ r) y, covered a R z w u := by
  let U := fun v => max 0 (min y (room a R X κ v))
  let H := fun v => rise a R v (κ v) (U v)
  have hu : ContinuousOn U (Icc 0 R) :=
    continuousOn_const.sup (continuousOn_const.inf
      ((L.cont 1).neg.sub (L.rate.mul L.slack_cont)))
  have hc : ContinuousOn H (Icc r R) := by
    have he : ContinuousOn (cost a) (Icc 0 R) := by unfold cost; fun_prop
    exact ((continuousOn_const.sub he).add (L.rate.mul hu)).mono (Icc_subset_Icc B.rpos le_rfl)
  have hg : ∀ v ∈ Icc r R, covered a R z w (H v) := by
    intro v hv
    refine L.usable B hz hv.1 ⟨B.rpos.trans hv.1,hv.2⟩ same
      (show 0 ≤ U v from le_max_left _ _) ?_
    unfold U
    rcases le_total (min y (room a R X κ v)) 0 with h'|h'
    · exact Or.inl (max_eq_left h')
    exact Or.inr ((max_eq_right h').le.trans (min_le_right _ _))
  have hs : H r=rise a R r (κ r) y := by
    unfold H U
    rw [min_eq_left (L.start_room B hr hy),max_eq_right hy.le]
  have ht : H R=0 := by
    have he : room a R X κ R=0 := by simp [room,extra,B.tipX,point]
    simp [H,U,he,min_eq_right hy.le,rise]
  intro u hh
  rcases le_total u 0 with h'|h'
  · exact B.nonpositive L.pos h'
  exact interval_cover hr hc hg u ⟨ht.le.trans h',hh.trans hs.ge⟩

end Front

end PL01.Family.TwoQuery.Planar
