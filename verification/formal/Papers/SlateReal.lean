import Papers.SlateSolve
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}

def RealState (A : Grid) : Set (State A) :=
  {u | u=lift (showReal u)}
lemma real_closed (A : Grid) : IsClosed (RealState A) :=
  isClosed_eq continuous_id' (continuous_pi fun i =>
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_apply i)))
lemma real_state (u : Point A) : lift u∈RealState A := by
  change lift u=lift (showReal (lift u))
  funext i
  simp [lift,showReal]
lemma real_scale {u : State A} (hu : u∈RealState A) (x : ℝ) :
    (x:ℂ) • u ∈ RealState A := by
  change u=lift (showReal u) at hu
  have he : (x:ℂ) • u=lift (x • showReal u) := by
    conv_lhs => rw [hu]
    funext i
    simp [lift]
  rw [he]
  exact real_state _
lemma lift_eq {u v : Point A} (h : lift u=lift v) : u=v := by
  funext i
  exact Complex.ofReal_injective (congrFun h i)
lemma real_norm (hs : |s|≤1) : ‖(s:ℂ)‖≤1 := by simpa using hs

namespace Patch.Tested
variable {D : Patch A} {F : System} (H : D.Tested F)
include H

lemma improve_real (hs : |s|≤1) {u : State A} (hu : ‖u‖≤1) {v : Point A} (he : u=lift v) :
    D.scaled F s u=lift (D.scaledReal F s v) := by
  let V := inst H.size (real_norm hs) hu s v
  funext i
  exact (V.scaled D F i (H.all i)).2.2 ⟨rfl,he⟩
lemma stays (hs : |s|≤1) : D.correction F s=lift (D.cReal F s) := by
  change D.correction F s∈RealState A
  apply H.tube.closed (real_norm hs) (real_closed A)
  · change (0:State A)=lift (showReal 0)
    funext i;simp [lift,showReal]
  intro u hu hb
  rw [improve,← Complex.ofReal_inv,H.improve_real hs hb (v:=showReal u) hu]
  exact real_scale (real_state _) _
lemma real (hs : |s|≤1) : D.analyticRoot F s=lift (D.root F s) := by
  funext i
  rw [analyticRoot,point,H.stays hs,main,A.predict_real]
  simp [lift,root,realPoint,main]
lemma lifted (hs : |s|≤1) {v : Point A} (hu : ‖lift v‖≤1) :
    D.residual F s (lift v)=lift (F.real A.n (D.time s) (D.realPoint s v)) := by
  let V := inst H.size (real_norm hs) hu s v
  funext i
  exact (V.runEq D F i (H.eq_ok i)).2.2 ⟨rfl,rfl⟩
lemma near (hs : |s|≤1) : ‖lift (D.cReal F s)‖≤1/8 := by
  rw [← H.stays hs]
  exact H.small_correction (real_norm hs)

theorem system (hs : |s|≤1) : F.real A.n (D.time s) (D.root F s)=0 := by
  have h := H.residual_zero (real_norm hs)
  rw [H.stays hs,H.lifted hs ((H.near hs).trans (by norm_num))] at h
  apply lift_eq
  rw [root,h]
  funext i;simp [lift]
theorem isolated (hs : |s|≤1) {v : Point A} (hv : ‖lift v‖≤1)
    (he : F.real A.n (D.time s) (D.realPoint s v)=0) : v=D.cReal F s := by
  have hh := H.lifted hs hv
  rw [he,show lift (A:=A) 0=0 by funext i;simp [lift]] at hh
  apply lift_eq
  rw [← H.stays hs]
  exact H.unique (real_norm hs) hv hh
end Patch.Tested

end PL01.Family.TwoQuery.Slate
