import Papers.Planar
/-! Paper III §5. The two half-lines. Negative steps reuse the first path.
A vanishing cross inner product permits translations of the second path. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.TwoQuery.Planar
open Interp
variable {a b p z x y h R r w v t u q k : ℝ} {X Y : ℝ → Space}


def covered (a R z w h : ℝ) : Prop :=
  ∃ r x y X Y,Base a R r h x y z w X Y

theorem Base.nonpositive (B : Base a R r h x y z w X Y)
    (ha : 0<a) (hu : u ≤ 0) : covered a R z w u := by
  have he : point (-u-(1-u)) (-(0:ℝ)) 0 = point (-1) 0 0 := by
    rw [show -u-(1-u)=-1 by ring, neg_zero]
  have hg : ∀ t ∈ Icc 0 R, good a R R u (1-u) 0 z w t (X t) := by
    intro t ht
    obtain ⟨h0,_,h2⟩ := good_iff.mp (B.capX t ht)
    have hm : X t 0+1 ≤ 0 := by linarith [cost_mono ha ht.1 ht.2]
    exact good_iff.mpr ⟨h0,by nlinarith only [h0,mul_nonneg_of_nonpos_of_nonpos hu hm],h2⟩
  exact ⟨R,1-u,0,X,X,B.Rpos,B.Rpos,Or.inr (by linarith),B.tipX,B.tipX.trans he.symm,
    B.fst,B.fst,hg,hg⟩

theorem Base.increase (B : Base a R r h 0 y z w X Y) (hu : h ≤ u) :
    covered a R z w u := by
  let Z := fun t => Y t+point (h-u) 0 0
  have hy : fast a r Z := by
    intro s hs t ht
    unfold Z
    rw [add_sub_add_right_eq_sub]
    exact B.snd s hs t ht
  refine ⟨r,0,y,X,Z,B.Rpos,B.rpos,B.side,B.tipX,?_,B.fst,hy,?_,?_⟩
  · unfold Z
    rw [B.tipY,point_axis,point_axis,point_axis]
    module
  · intro t ht
    obtain ⟨h0,h1,h2⟩ := good_iff.mp (B.capX t ht)
    exact good_iff.mpr ⟨h0,by simpa only [zero_mul,add_zero] using h1,h2⟩
  intro t ht
  obtain ⟨h0,h1,h2⟩ := good_iff.mp (B.capY t ht)
  apply good_iff.mpr
  have hz : Z t 0=Y t 0+(h-u) := rfl
  have h1' : Z t 1=Y t 1 := by simp [Z,point]
  have h2' : Z t 2=Y t 2 := by simp [Z,point]
  rw [hz,h1',h2']
  exact ⟨by linarith,by simpa only [zero_mul,add_zero] using h1,h2⟩

theorem interval_cover {l m : ℝ} {H : ℝ → ℝ} (hl : l ≤ m)
    (hc : ContinuousOn H (Icc l m))
    (hbase : ∀ v ∈ Icc l m,covered a R z w (H v)) :
    ∀ h ∈ Icc (H m) (H l), covered a R z w h := by
  intro h hh
  obtain ⟨v,hv,rfl⟩ := intermediate_value_Icc' hl hc hh
  exact hbase v hv

end PL01.Family.TwoQuery.Planar
