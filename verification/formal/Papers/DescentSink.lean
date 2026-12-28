import Family.Composite
/-! A continuous descent principle on a complete metric space. -/
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {X : Type*} [MetricSpace X] {f : X → ℝ} {x y z : X}

def down (f : X → ℝ) (x : X) := {y | f y+dist y x≤f x}

lemma down_self (f : X → ℝ) (x : X) : x∈down f x := by simp [down]

lemma down_trans (h : y∈down f x) (h' : z∈down f y) : z∈down f x := by
  simp only [down,mem_ofPred_eq] at *
  linarith only [h,h',dist_triangle z y x]

lemma down_step (hb : BddBelow (range f)) (x : X) :
    ∃ y∈down f x, ∀ z∈down f x, 2*f y≤f z+f x := by
  have hn : (f '' down f x).Nonempty := ⟨f x,mem_image_of_mem f (down_self _ _)⟩
  have hl (z) (hz : z∈down f x) : sInf (f '' down f x)≤f z :=
    csInf_le (hb.mono (image_subset_range _ _)) (mem_image_of_mem f hz)
  rcases (hl x (down_self _ _)).eq_or_lt with e|e
  · exact ⟨x,down_self _ _,fun z hz => by linarith only [e,hl z hz]⟩
  obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := exists_lt_of_csInf_lt hn
    (show sInf (f '' down f x)<(sInf (f '' down f x)+f x)/2 by linarith)
  exact ⟨y,hy,fun z hz => by linarith only [h,hl z hz]⟩

theorem sink [CompleteSpace X] (hf : Continuous f) (hb : BddBelow (range f)) (x : X) :
    ∃ y : X, ∀ z∈down f y, z=y := by
  choose step hs ht using down_step hb
  let v : ℕ → X := Nat.rec x (fun _ => step)
  have h (n m : ℕ) (hn : n ≤ m) : v m∈down f (v n) := by
    induction hn with
    | refl => exact down_self _ _
    | step _ ih => exact down_trans ih (hs _)
  have ha : Antitone (fun i => f (v i)) :=
    fun _ _ hm => (le_add_of_nonneg_right dist_nonneg).trans (h _ _ hm)
  have hd : BddBelow (range (fun i => f (v i))) :=
    hb.mono (by rintro _ ⟨i,rfl⟩;exact mem_range_self (v i))
  let L := ⨅ i, f (v i)
  have hh : Tendsto (fun i => f (v i)) atTop (𝓝 L) := tendsto_atTop_ciInf ha hd
  have hv : CauchySeq v := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε he
    obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds (show L<L+ε by linarith))).exists
    refine ⟨n,fun m hm => ?_⟩
    have h1 : f (v m)+dist (v m) (v n)≤f (v n) := h _ _ hm
    have h2 : L≤f (v m) := ciInf_le hd m
    change f (v n)<L+ε at hn
    linarith
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hv
  have h1 (n : ℕ) : y∈down f (v n) :=
    (isClosed_le (hf.add (continuous_id.dist continuous_const)) continuous_const).mem_of_tendsto
      hy (eventually_atTop.2 ⟨n,h n⟩)
  refine ⟨y,fun z hz => ?_⟩
  have hm := hf.continuousAt.tendsto.comp hy
  have hm' := hm.comp (tendsto_add_atTop_nat 1)
  have hw : 2*f y≤f z+f y :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hm') (tendsto_const_nhds.add hm)
      (Eventually.of_forall fun n => ht (v n) _ (down_trans (h1 n) hz))
  change f z+dist z y≤f y at hz
  exact dist_le_zero.mp (by linarith)
end PL01.Family.PG.Action
