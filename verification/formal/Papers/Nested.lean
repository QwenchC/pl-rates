import Papers.Subdivision
import Papers.Estimate
/-! Paper II §11. Exact nesting under doubling of the number of intervals. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Interp.Table
variable {n k : ℕ} {a m t : ℝ} {q : ℕ → ℝ}
variable {A : Fin (n+1) → Fin (n+1) → ℝ} {d : Fin (n+1) → Site E}
variable {Y : Fin (n+1) → ℕ → E} {X : Fin (n+1) → ℝ → E}


omit [CompleteSpace E] in
lemma refine_grid (hk : 0<k) (H : InnerGrid a m d k (nodeTime k) Y) :
    InnerGrid a m d (2*k) (nodeTime (2*k)) (divide Y) := by
  refine ⟨⟨H.nn,?_,?_,?_,?_⟩,?_⟩
  · intro i
    exact (even_point Y i 0).trans (H.tip i)
  · intro i j hj
    let r := j/2
    have hr : r<k := by unfold r;omega
    have h := split_speed (H.segment i r hr) (portion_mem r)
    rcases (show j=2*r ∨ j=2*r+1 by unfold r; omega) with he|he
    · rw [he,even_point,even_time,odd_time hk,odd_point]
      exact h.1
    rw [he,show 2*r+1+1=2*(r+1) by omega,even_point,even_time,odd_time hk,odd_point]
    exact h.2
  · intro i j hj l
    let r := j/2
    rcases (show j=2*r ∨ j=2*r+1 by unfold r; omega) with he|he
    · rw [he,even_point,even_time]
      exact H.test i r (by omega) l
    rw [he,odd_point,odd_time hk]
    exact bernstein (H.test i r (by omega) l) (H.test i (r+1) (by omega) l)
      (H.mid i r (by omega) l) (portion_mem r)
  · intro hm i j
    rw [even_point,even_point,H.common hm i j]
  · intro i j hj l
    let r := j/2
    have hr : r<k := by unfold r;omega
    have h := split_middle (H.test i r hr.le l) (H.test i (r+1) hr l)
      (H.mid i r hr l) (portion_mem r)
    rcases (show j=2*r ∨ j=2*r+1 by unfold r; omega) with he|he
    · rw [he,even_point,even_time,odd_time hk,odd_point]
      exact h.1
    rw [he,show 2*r+1+1=2*(r+1) by omega,even_point,even_time,odd_time hk,odd_point]
    exact h.2

theorem refine_lower (hk : 0<k) :
    lowerSet A a m k ⊆ lowerSet A a m (2*k) := by
  rintro _ ⟨D,_,_,hc,f,Z,h,hx,hv,hg,rfl⟩
  exact ⟨D,_,_,hc,f,_,h,hx,hv,refine_grid hk hg,rfl⟩

theorem thin_upper : upperSet A a m (2*k) ⊆ upperSet A a m k := by
  rintro _ ⟨D,_,_,hc,f,Z,h,hx,hv,hg,rfl⟩
  refine ⟨D,_,_,hc,f,(fun i j => Z i (2*j)),h,hx,hv,⟨hg.nn,?_,?_,?_,hg.common⟩,rfl⟩
  · intro i
    simpa using hg.tip i
  · intro i j hj
    simpa only [even_time] using hg.travel i
      (show 2*j ≤ 2*(j+1) by omega) (by omega)
  · intro i j hj l
    simpa only [even_time] using hg.test i (2*j) (by omega) l

theorem doubling (ha : 0<a) (hm : m≤0) (hs : 0≤a+m) (hk : 0<k) :
    upper A a m (2*k) ≤ upper A a m k ∧
    ((lowerSet A a m k).Nonempty → lower A a m k ≤ lower A a m (2*k)) := by
  have ht := true_nonempty (A:=A) ha hm hs
  have hp : 0 < 2*k := by omega
  exact ⟨csSup_le_csSup (upper_bound hm hk) (ht.mono (include_true ha hm hs hp)) thin_upper,
    fun h => csSup_le_csSup ((true_bound ha hm hs).mono (include_lower ha hm hs hp))
      h (refine_lower hk)⟩

end Interp.Table
end PL01.Family
