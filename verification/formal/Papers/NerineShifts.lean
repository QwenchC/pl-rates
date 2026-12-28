import Papers.NerineRadius
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Oracle
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n i : ℕ} {q : Plan}
variable [CompleteSpace E] {F : Smooth E} {A B P H C U V X : E}

lemma shift_zero (q : Plan) (F : Smooth E) (A : E) : shift q F A 0=0 := by
  simp [shift,point_zero]

lemma shift_diff (g : Ready q) (F : Smooth E) (A : E)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖shift q F A s-shift q F A t‖ ≤ diam q*‖A‖ := by
  rw [shift,shift,sub_sub_sub_cancel_right]
  exact (ng_lip _ _ _).trans (distance g.diam A hs ht)

lemma shift_size (g : Ready q) (F : Smooth E) (A : E)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖shift q F A s‖ ≤ diam q*‖A‖ := by
  simpa only [shift_zero,sub_zero] using shift_diff g F A hs (left_mem_Icc.mpr zero_le_one)

namespace Sample
variable (r : Sample q F n A B P H U V X)
include r
lemma gradient (s : ℝ) : negGrad F (point q A s)=B+(P+shift q F A s) := by
  unfold shift
  rw [←add_assoc,←r.t,add_sub_cancel]

lemma mean_size (g : Ready q) : ‖H‖ ≤ diam q*‖A‖ := by
  rw [←r.avg]
  exact avg_norm r.pos fun _ hi => shift_size g F A (center_mem hi)

lemma variation (g : Ready q) (hi : i < n) :
    ‖shifts q F A n i-H‖ ≤ diam q*‖A‖ := by
  have h := avg_norm r.pos (f:=fun j => shifts q F A n i-shifts q F A n j)
    fun _ hj => shift_diff g F A (center_mem hi) (center_mem hj)
  rwa [avg_sub,avg_const r.pos,r.avg] at h

lemma long (g : Ready q) (m : Model q.D F) : ‖B‖ ≤ 1.5*‖A‖ := by
  have h := grow m g 0 (c:=1+q.h) (a:=1.5) (by linarith only [g.h.1])
      (by linarith only [g.h.2]) (by norm_num)
  rw [r.a,zero_add,←Plan.siteB,r.b] at h
  exact h
end Sample

end PL01.Family.Coin.Seeds.Interval
