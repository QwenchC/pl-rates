import Papers.PetalSector
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C H K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}

def joinAt (s : ℝ) (T Y : ℝ → Space) (t : ℝ) := if t≤ s then T t else Y t

structure Run (T : ℝ → Space) (a b : ℝ) : Prop where
  order : a≤b
  cont : Continuous T
  norm : ∀ t∈Icc a b, ‖T t‖=1

structure Share (T : ℝ → Space) (a b : ℝ) (G : Space) (d : ℝ) : Prop where
  le : ∀ t∈Icc a b, ⟪G,T t⟫≤ t
  val : (∫ t in a..b, t-⟪G,T t⟫)=d

lemma join_left (h : t≤b) : joinAt b T Y t=T t := ite_eq_left h
lemma join_right (e : T b=Y b) (h : b≤ t) : joinAt b T Y t=Y t := by
  rcases h.eq_or_lt with rfl|h
  · rw [join_left le_rfl,e]
  exact ite_eq_right h.not_ge

lemma Run.join (L : Run T a b) (M : Run Y b c) (e : T b=Y b) :
    Run (joinAt b T Y) a c := by
  refine ⟨L.order.trans M.order,L.cont.if_le M.cont continuous_id' continuous_const
    (fun t ht => by change t=b at ht;rw [ht,e]),?_⟩
  intro t ht
  rcases le_total t b with h|h
  · rw [join_left h,L.norm _ ⟨ht.1,h⟩]
  rw [join_right e h,M.norm _ ⟨h,ht.2⟩]

lemma Share.join (L : Run T a b) (M : Run Y b c) (e : T b=Y b)
    (F : Share T a b G d) (H : Share Y b c G f) :
    Share (joinAt b T Y) a c G (d+f) := by
  constructor
  · intro t ht
    rcases le_total t b with h|h
    · rw [join_left h]
      exact F.le _ ⟨ht.1,h⟩
    rw [join_right e h]
    exact H.le _ ⟨h,ht.2⟩
  have hc : Continuous (fun t => t-⟪G,joinAt b T Y t⟫) := continuous_id'.sub (continuous_const.inner (𝕜:=ℝ) (f:=fun _ => G) (L.join M e).cont)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a b)
    (hc.intervalIntegrable b c),← F.val,← H.val]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le L.order]
    intro t ht
    simp only [join_left ht.2]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le M.order]
    intro t ht
    simp only [join_right e ht.1]

lemma Share.zero (hh : ∀ t∈Icc a b, ⟪G,T t⟫=t) (hle : a≤b) : Share T a b G 0 := by
  refine ⟨fun _ ht => (hh _ ht).le,?_⟩
  have H : EqOn (fun t => t-⟪G,T t⟫) (fun _ => 0) (uIcc a b) := by
    rw [uIcc_of_le hle]
    intro t ht
    exact sub_eq_zero.mpr (hh t ht).symm
  rw [intervalIntegral.integral_congr H]
  simp

end PL01.Family.TwoQuery.Pattern
