import Papers.OpalIdentity
import Papers.FlaxHalf
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Decimals
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

variable {A : Grid} {D E : Patch A} {F : System} {t : ℝ}

def compareAt (D E : Patch A) :=
  D.meetAt E 0 ((D.mid:ℤ)-E.mid) E.width

lemma matched (H : D.Tested F) (K : E.Tested F) (ht : compareAt D E=true)
    (hc : D.center∈Icc E.left E.right)
    (hd : t∈Icc D.left D.right) (he : t∈Icc E.left E.right) :
    D.branch F t=E.branch F t := by
  have hh : D.center∈Icc D.left D.right := by
    unfold Patch.left Patch.right Patch.time
    exact ⟨by linarith [H.span_pos],by linarith [H.span_pos]⟩
  have hw : 0<E.width := by
    by_contra! k
    have h := K.span_pos
    simp [Patch.span,Grid.real,Nat.eq_zero_of_le_zero k] at h
  apply equal_overlap H.field K.field hh hc _ hd he
  apply H.merge K (H.domain hh).nh (K.domain hc).nh
  refine H.matchAt K hw ?_ ?_ ht
  · simp [Patch.coord]
  · rw [Patch.coord,Patch.center,Patch.center,Patch.span,Grid.real,Grid.real,Grid.real]
    have hn := A.up_real
    push_cast
    field_simp

lemma sqrt_cover {p a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hl : a^2≤p/(1-p)) (hu : p/(1-p)≤b^2) :
    coordinate p∈Icc a b := by
  unfold coordinate
  exact ⟨(Real.sqrt_sq ha).symm.trans_le (Real.sqrt_le_sqrt hl),
    (Real.sqrt_le_sqrt hu).trans_eq (Real.sqrt_sq hb)⟩

end PL01.Family.TwoQuery.Slate.Decimals
