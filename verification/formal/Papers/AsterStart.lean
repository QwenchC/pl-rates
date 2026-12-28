import Papers.PetalAdmit
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}

/-- On normalized time [0,1] the cumulative weight jumps at s, evolves as f,
and can acquire an additional atom at 1. This includes a pure terminal atom. -/
structure Ramp (s u : ℝ) (f : ℝ → ℝ) : Prop where
  bounds : s∈Icc (0:ℝ) 1
  cont : ContinuousOn f (Icc s 1)
  mono : MonotoneOn f (Icc s 1)
  lo : 0≤f s
  hi : f 1≤u

def cumulative (s u : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  if x< s then 0 else if x<1 then f x else u
lemma cum_before (hx : x< s) (u : ℝ) (f : ℝ → ℝ) : cumulative s u f x=0 :=
  ite_eq_left hx
lemma cum_middle (hx : x∈Ico s 1) (u : ℝ) (f : ℝ → ℝ) : cumulative s u f x=f x := by
  rw [cumulative,ite_eq_right (not_lt.mpr hx.1),ite_eq_left hx.2]
namespace Ramp
variable (M : Ramp s u f)
include M

lemma above (hx : x∈Icc s 1) : 0≤f x :=
  M.lo.trans (M.mono ⟨le_rfl,M.bounds.2⟩ hx hx.1)
lemma below (hx : x∈Icc s 1) : f x≤u :=
  (M.mono hx ⟨M.bounds.2,le_rfl⟩ hx.2).trans M.hi
lemma positive : 0≤u := M.lo.trans (M.below ⟨le_rfl,M.bounds.2⟩)
lemma after (hx : 1≤x) : cumulative s u f x=u := by
  rw [cumulative,ite_eq_right (not_lt.mpr (M.bounds.2.trans hx)),ite_eq_right (not_lt.mpr hx)]
lemma increasing : Monotone (cumulative s u f) := by
  intro x y h
  rcases lt_or_ge y s with hy|hy
  · rw [cum_before hy,cum_before (h.trans_lt hy)]
  rcases lt_or_ge x 1 with hx|hx
  · rcases lt_or_ge x s with hs|hs
    · rw [cum_before hs]
      rcases lt_or_ge y 1 with h'|h'
      · rw [cum_middle ⟨hy,h'⟩]
        exact M.above ⟨hy,h'.le⟩
      rw [M.after h']
      exact M.positive
    rw [cum_middle ⟨hs,hx⟩]
    rcases lt_or_ge y 1 with h'|h'
    · rw [cum_middle ⟨hy,h'⟩]
      exact M.mono ⟨hs,hx.le⟩ ⟨hy,h'.le⟩ h
    rw [M.after h']
    exact M.below ⟨hs,hx.le⟩
  rw [M.after hx,M.after (hx.trans h)]

lemma right (x : ℝ) : ContinuousWithinAt (cumulative s u f) (Ici x) x := by
  rcases lt_or_ge x s with h|h
  · apply continuousWithinAt_const.congr_of_eventuallyEq _ (cum_before h _ _)
    filter_upwards [Ico_mem_nhdsGE h] with t ht using cum_before ht.2 _ _
  rcases lt_or_ge x 1 with h'|h'
  · have hc := (M.cont x ⟨h,h'.le⟩).mono_of_mem_nhdsWithin (s:=Ici x)
      (mem_of_superset (Icc_mem_nhdsGE h') (Icc_subset_Icc_left h))
    apply hc.congr_of_eventuallyEq _ (cum_middle ⟨h,h'⟩ _ _)
    filter_upwards [Ico_mem_nhdsGE h'] with t ht using cum_middle ⟨h.trans ht.1,ht.2⟩ _ _
  apply continuousWithinAt_const.congr_of_eventuallyEq _ (M.after h')
  filter_upwards [self_mem_nhdsWithin] with t ht using M.after (h'.trans ht)
end Ramp

def Ramp.cdf (M : Ramp s u f) : StieltjesFunction ℝ :=
  ⟨cumulative s u f,M.increasing,M.right⟩

end PL01.Family.TwoQuery.Pattern
