import Papers.Front
/-! Paper III. Translation of a prefix of path zero, preserving the three supports. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.TwoQuery.Planar
open Interp
variable {a b p z x y h R r w v t u q k : ℝ} {X Y : ℝ → Space}

variable {V : ℝ} {κ : ℝ → ℝ}


def follow (X : ℝ → Space) (a R v y : ℝ) (t : ℝ) :=
  X t-X v+point (-(cost a R-cost a v)-1) (-y) 0

namespace Front
variable (L : Front a R V X κ)
include L

lemma start_room (B : Base a R r (rise a R r (κ r) y) (1-κ r*y) y z w X Y)
    (hr : r ≤ R) (hy : 0<y) : y ≤ room a R X κ r := by
  let l := max r V
  have hr' : r ∈ Icc 0 R := ⟨B.rpos,hr⟩
  have hl : l ∈ Icc V R := ⟨le_max_right _ _,max_le hr L.mid.2⟩
  have hl' : l ∈ Icc 0 R := ⟨L.mid.1.trans hl.1,hl.2⟩
  have hk : κ l=κ r := by
    rcases le_total V r with h|h
    · rw [show l=r from max_eq_left h]
    rw [show l=V from max_eq_right h,L.below r ⟨B.rpos,h⟩]
  have ht := L.tangent hl' hr'
  have ht' := L.tangent hr' hl'
  rw [hk] at ht'
  have hs := L.tight B.tipX hl
  have hc := (good_iff.mp (B.capX l hl')).2.1
  unfold rise at hc
  unfold extra at hs
  have hd : X l 1-X r 1 = κ r*(X l 0-X r 0) := by linarith only [ht,ht']
  apply le_of_mul_le_mul_left _ hy
  unfold room extra
  linear_combination hc + hs - y*hd

lemma new_cut (ht : t ∈ Icc 0 R) (hv : v ∈ Icc 0 R)
    (h0 : cost a R + (X t 0+1) ≤ cost a t)
    (hy : 0 ≤ u) (hu : u=0 ∨ u ≤ room a R X κ v) :
    cost a v+(1-κ v*u)*(X t 0+rise a R v (κ v) u+(1-κ v*u))+u*(X t 1+u)
      ≤ cost a t := by
  unfold rise
  rcases hu with rfl|hu
  · linarith
  unfold room extra at hu
  linear_combination h0 + u*(L.tangent ht hv) + u*hu

lemma own_cut (ht : t ∈ Icc 0 v) (hv : v ∈ Icc 0 R) (hy : 0 ≤ u) :
    cost a v+(1-κ v*u)*((follow X a R v u t) 0+rise a R v (κ v) u+(1-κ v*u))+
      u*((follow X a R v u t) 1+u) ≤ cost a t := by
  have ht' : t ∈ Icc 0 R := ⟨ht.1,ht.2.trans hv.2⟩
  have he := L.slack_decr ht' hv ht.2
  unfold extra at he
  simp [follow,point,rise]
  linear_combination he + u*(L.tangent ht' hv)

lemma height (ht : t ∈ Icc 0 v) (hv : v ∈ Icc 0 R) :
    cost a R + ((follow X a R v u t) 0+1) ≤ cost a t := by
  have he := L.slack_decr ⟨ht.1,ht.2.trans hv.2⟩ hv ht.2
  unfold extra at he
  simp [follow,point]
  linarith only [he]

lemma third (B : Base a R r h x y z w X Y)
    (hz : 0 ≤ z) (hr : r ≤ v) (hv : v ∈ Icc 0 R)
    (same : ∀ t ∈ Icc 0 r,Y t 2=X t 2-X r 2) (ht : t ∈ Icc 0 v) :
    cost a w+z*((follow X a R v u t) 2+z) ≤ cost a t := by
  have hm : r ∈ Icc 0 R := ⟨B.rpos,hr.trans hv.2⟩
  simp [follow,point]
  rcases le_total t r with h'|h'
  · have h1 := (good_iff.mp (B.capY t ⟨ht.1,h'⟩)).2.2
    rw [same _ ⟨ht.1,h'⟩] at h1
    have h2 : X r 2 ≤ X v 2 := L.depth hm hv hr
    linear_combination h1 + z*h2
  have h1 := (good_iff.mp (B.capY r ⟨B.rpos,le_rfl⟩)).2.2
  rw [same _ ⟨B.rpos,le_rfl⟩] at h1
  have h2 : X t 2 ≤ X v 2 := L.depth ⟨ht.1,ht.2.trans hv.2⟩ hv ht.2
  linear_combination h1 + z*h2 + cost_mono L.pos B.rpos h'

end Front

end PL01.Family.TwoQuery.Planar
