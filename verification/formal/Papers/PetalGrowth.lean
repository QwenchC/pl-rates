import Papers.PetalJoin
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C H K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}

def loss (T : ℝ → Space) (G : Space) (s t : ℝ) := ∫ x in s..t, x-⟪G,T x⟫
def Limit (T : ℝ → Space) (r : ℝ) (G : Space) (d : ℝ) :=
  ∀ u∈Icc (0:ℝ) r,loss T G u r≤d

lemma loss_add (hc : Continuous T) (G : Space) (a b c : ℝ) :
    loss T G a b+loss T G b c=loss T G a c := by
  have hi : Continuous (fun t => t-⟪G,T t⟫) := continuous_id'.sub (continuous_const.inner hc)
  exact intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable a b)
    (hi.intervalIntegrable b c)
lemma loss_flat (ht : a≤b) (he : ∀ t∈Icc a b,⟪G,T t⟫=t) : loss T G a b=0 :=
  (Share.zero he ht).val

lemma loss_nonpos (ht : a≤b) (he : ∀ t∈Icc a b,t≤⟪G,T t⟫) : loss T G a b≤0 := by
  unfold loss
  rw [← neg_nonneg,← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_nonneg ht (fun _ hu => neg_nonneg.mpr (sub_nonpos.mpr (he _ hu)))

lemma Share.ceiling (H : Share T v r G d) (hc : Continuous T)
    (hh : ∀ t∈Icc 0 v, t≤⟪G,T t⟫) : Limit T r G d := by
  intro u hu
  have e : loss T G v r=d := H.val
  rcases le_total u v with h|h
  · have hs : loss T G u v≤0 := by
      exact loss_nonpos h (fun _ ht => hh _ ⟨hu.1.trans ht.1,ht.2⟩)
    linarith [loss_add hc G u v r]
  have hs : 0≤loss T G v u := by
    apply intervalIntegral.integral_nonneg h
    intro t ht
    exact sub_nonneg.mpr (H.le _ ⟨ht.1,ht.2.trans hu.2⟩)
  linarith [loss_add hc G v u r]

lemma line_run (he : ‖D‖=1) (hr : 0≤r) : Run (fun _ => D) 0 r :=
  ⟨hr,continuous_const,fun _ _ => he⟩
lemma line_cost (he : r≤⟪G,D⟫) : Limit (fun _ => D) r G 0 := by
  intro t ht
  exact loss_nonpos ht.2 (fun _ hu => hu.2.trans he)

def start (v : ℝ) (T : ℝ → Space) := joinAt v (fun _ => T v) T
lemma start_left (ht : t≤v) : start v T t=T v := join_left ht
lemma start_right (ht : v≤ t) : start v T t=T t := join_right rfl ht

lemma Run.starting (L : Run T v r) (hv : 0≤v) : Run (start v T) 0 r :=
  (line_run (L.norm _ ⟨le_rfl,L.order⟩) hv).join L rfl

lemma Share.starting (L : Run T v r) (hv : 0≤v)
    (H : Share T v r G d) (he : ⟪G,T v⟫=v) : Limit (start v T) r G d := by
  have H' : Share (start v T) v r G d := by
    constructor
    · intro t ht
      rw [start_right ht.1]
      exact H.le _ ht
    rw [← H.val]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le L.order]
    exact fun _ ht => by simp only [start_right ht.1]
  apply H'.ceiling (L.starting hv).cont
  intro t ht
  rw [start_left ht.2,he]
  exact ht.2

end PL01.Family.TwoQuery.Pattern
