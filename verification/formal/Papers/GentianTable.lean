import Papers.GentianSchedules
import Papers.GentianAbove0
import Papers.GentianBelow0
import Papers.GentianAbove1
import Papers.GentianBelow1
import Papers.GentianAbove2
import Papers.GentianBelow2
import Papers.GentianAbove3
import Papers.GentianBelow3
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Interp.Table.Example
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {k j : ℕ} {h b : ℝ} {d : Fin 3 → Site E} {Y : Fin 3 → ℕ → E}

open Schedule Check
def Bracket (h b : ℝ) (k : ℕ) (l u : ℝ) : Prop :=
  l ≤ lower (plan h b) 1 0 k ∧ lower (plan h b) 1 0 k ≤ Schedule.worst C [h,b] ∧
    Schedule.worst C [h,b] ≤ upper (plan h b) 1 0 k ∧ upper (plan h b) 1 0 k ≤ u

lemma close_bracket {l u : ℝ} (hk : 0<k)
    (hl : ∃ y∈lowerSet (plan h b) 1 0 k,l≤y)
    (hu : ∀ y∈upperSet (plan h b) 1 0 k,y≤u) : Bracket h b k l u := by
  obtain ⟨y,hy,hs⟩ := hl
  have hm := master (h:=h) (b:=b)
  have below : BddAbove (lowerSet (plan h b) 1 0 k) :=
    ⟨subopt h b,fun _ h => lower_true hk h⟩
  have above := include_true one_pos le_rfl (by norm_num) hk hm.1
  rw [Bracket,exact]
  exact ⟨hs.trans (le_csSup below hy),csSup_le ⟨y,hy⟩ (fun _ h => lower_true hk h),
    le_csSup (upper_bound le_rfl hk) above,csSup_le ⟨_,above⟩ hu⟩

theorem performance_table :
    Bracket (4/3) 0 128 0.162978114103 0.162996656105 ∧
    Bracket (4/3) (4/3) 128 0.026560945595 0.026567716285 ∧
    Bracket (5/4) (29/20) 64 0.031107684343 0.031125414371 ∧
    Bracket (29/20) (5/4) 64 0.029968876187 0.029996792598 := by
  refine ⟨?_,?_,?_,?_⟩
  · have h := close_bracket (by norm_num) Row0.certified_inner Row0.certified_outer
    norm_num at h ⊢
    exact h
  · have h := close_bracket (by norm_num) Row1.certified_inner Row1.certified_outer
    norm_num at h ⊢
    exact h
  · have h := close_bracket (by norm_num) Row2.certified_inner Row2.certified_outer
    norm_num at h ⊢
    exact h
  · have h := close_bracket (by norm_num) Row3.certified_inner Row3.certified_outer
    norm_num at h ⊢
    exact h

/-- The two variable schedules are separated even after allowing for both
    outward rounding margins. -/
theorem order_effect :
    Schedule.worst C [29/20,5/4]+0.001110891745 ≤ Schedule.worst C [5/4,29/20] := by
  rw [exact,exact]
  linarith only [Row2.below,Row3.above]

theorem disjoint : Schedule.worst C [29/20,5/4] < Schedule.worst C [5/4,29/20] := by
  linarith only [order_effect]

theorem short : Schedule.worst C [4/3]∈Icc (0.162978114103:ℝ) 0.162996656105 := by
  have h0 : scores.{0} C [4/3,0]=scores.{0} C [4/3] := by
    simp [scores,run,PL01.step]
  have hv : Schedule.worst C [4/3,0]=Schedule.worst C [4/3] := congrArg sSup h0
  have ht := performance_table.1
  rw [← hv]
  exact ⟨ht.1.trans ht.2.1,ht.2.2.1.trans ht.2.2.2⟩

end PL01.Family.Interp.Table.Example
