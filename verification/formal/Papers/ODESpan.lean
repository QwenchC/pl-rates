import Papers.ODEBall
/-! Patching a centered fundamental pair over the full open interval. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.ODESpan
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r t a b : ℝ} {f : ℝ → E → E} {y : ℝ → E} {x : E} {L : ℝ≥0}

def spanBound (f : ℝ → E → E) := ∀ r∈Ioo (0:ℝ) 1, ∃ L, Bound f r L

lemma spanBound.eq (H : spanBound f) {z : ℝ → E}
    (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1)
    (hy : ∀ u∈Ioo (-a) a, HasDerivAt y (f u (y u)) u)
    (hz : ∀ u∈Ioo (-b) b, HasDerivAt z (f u (z u)) u)
    (he : y 0=z 0) (h : |t|<a) (h' : |t|<b) : y t=z t := by
  obtain ⟨L,hl⟩ := H a ha
  have hs : 0 < min a b := lt_min ha.1 hb.1
  have hA : Ioo (-(min a b)) (min a b) ⊆ Ioo (-a) a :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hB : Ioo (-(min a b)) (min a b) ⊆ Ioo (-b) b :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  exact ODE_solution_unique_of_mem_Ioo (s:=fun _ => univ) (v:=f) (f:=y) (g:=z)
    (fun u hu => (hl.lip u (Ioo_subset_Icc_self (hA hu))).lipschitzOnWith)
    ⟨neg_lt_zero.mpr hs,hs⟩ (fun u hu => ⟨hy u (hA hu),mem_univ _⟩)
    (fun u hu => ⟨hz u (hB hu),mem_univ _⟩) he (abs_lt.mp (lt_min h h'))

theorem spanBound.solution [CompleteSpace E] (H : spanBound f) (x : E) :
    ∃ y : ℝ → E, y 0=x ∧ ∀ t : ℝ, |t|<1 → HasDerivAt y (f t (y t)) t := by
  have hh (r : ℝ) : ∃ y : ℝ → E, y 0=x ∧
      (r∈Ioo (0:ℝ) 1 → ∀ t∈Ioo (-r) r, HasDerivAt y (f t (y t)) t) := by
    by_cases hr : r∈Ioo (0:ℝ) 1
    · obtain ⟨_,hL⟩ := H r hr
      obtain ⟨y,hy,hd⟩ := hL.solve hr.1 x
      exact ⟨y,hy,fun _ => hd⟩
    exact ⟨fun _ => x,rfl,fun h => (hr h).elim⟩
  choose Z hz hd using hh
  let R (t : ℝ) := (|t|+1)/2
  let y (t : ℝ) := Z (R t) t
  have hr (v : ℝ) (hv : |v|<1) : R v ∈ Ioo (0:ℝ) 1 ∧ |v|<R v := by
    unfold R
    exact ⟨⟨by positivity,by linarith⟩,by linarith⟩
  refine ⟨y,hz _,?_⟩
  intro t ht
  obtain ⟨ht',hh⟩ := hr _ ht
  have he : y =ᶠ[𝓝 t] (Z (R t)) := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hh).1 (abs_lt.mp hh).2] with v hv
    have hu := abs_lt.mpr hv
    obtain ⟨h1,h2⟩ := hr v (hu.trans ht'.2)
    exact H.eq (y:=Z (R v)) (z:=Z (R t)) h1 ht' (hd _ h1) (hd _ ht') ((hz _).trans (hz _).symm) h2 hu
  exact (hd _ ht' t (abs_lt.mp hh)).congr_of_eventuallyEq he
end PL01.Family.ODESpan
