import Family.FirstNear
/-! Exact selection and attainment theorem, for every horizon at least two. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]


open Remote
variable {L μ ν : ℝ} {I : Set ℝ} {N : ℕ}

def nearestResults (L μ ν : ℝ) (I : Set ℝ) (N : ℕ) : Set ℝ :=
  { y | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (f : E → ℝ) (g : E → E) (f₀ : ℝ) (x : ℕ → E),
    Objective f g L μ f₀ ∧ Lower f g ν ∧ IsGLB (Set.range f) f₀ ∧ f₀ < f (x 0) ∧
      (∀ i < N, NearestMove f g I (x i) (x (i+1))) ∧ y = (f (x N)-f₀)/(f (x 0)-f₀) }


/-- Only the negative-lower-curvature interior imposes an additional test. -/
def Selectable (L μ ν : ℝ) : Prop :=
  ∀ hi : Interior (μ/L) (ν/L), 0 < (param hi).m → (param hi).Xi ≤ 1

lemma chosen_iff (hi : Interior (μ/L) (ν/L)) (hm : 0 < (param hi).m) :
    Selectable L μ ν ↔ (param hi).Xi ≤ 1 :=
  ⟨fun h => h hi hm,fun h _ _ => h⟩

lemma selectable_sharp (H : Range L μ ν) (hc : Selectable L μ ν) (hi : optimal L μ ν ∈ I) :
    Run Plane L μ ν (lineRate L μ ν) I := by
  apply run_sharp H hi
  by_cases he : Interior (μ/L) (ν/L)
  · rcases le_or_gt (param he).m 0 with hm|hm
    · have hl : 0 ≤ (param he).lower :=
        div_nonneg (neg_nonneg.mpr hm) (param he).hn.le
      rw [param_lower] at hl
      exact convex_line_sharp H.valid hl
    have hh := choice_sharp (param he) hm (hc he hm)
    rw [param_p,param_lower] at hh
    rwa [lineRate,optimum_interior he,bestStep,dite_eq_left he]
  exact Balanced.sharp H.valid he

lemma unique_subset_near (hI : Ici 0 ⊆ I) :
    uniqueLineResults L μ ν I N ⊆ nearestResults L μ ν I N := by
  rintro _ ⟨E,a,b,c,f,g,w,x,B,h₁,h₂,h₃,h₄,he⟩
  exact ⟨E,a,b,c,f,g,w,x,B,h₁,h₂,h₃,fun i _ => unique_nearest (hI self_mem_Ici) (h₄ i),he⟩

lemma nearest_subset : nearestResults L μ ν I N ⊆ lineResults L μ ν I N := by
  rintro _ ⟨E,a,b,c,f,g,w,x,B,h₁,h₂,h₃,h₄,he⟩
  exact ⟨E,a,b,c,f,g,w,x,B,h₁,h₂,h₃,fun i h => nearest_move (h₄ i h),he⟩

theorem nearest_supremum (H : Range L μ ν) (hI : Ici 0 ⊆ I) (N : ℕ) :
    IsLUB (nearestResults L μ ν I N) (lineRate L μ ν^N) := by
  have he := exact_line H (Ioi_subset_Ici_self.trans hI) N
  exact ⟨fun _ h => he.1.1 (nearest_subset h),fun _ h => he.2.2
    (fun _ h' => h (unique_subset_near hI h'))⟩

theorem nearest_iff (H : Range L μ ν) (hI : Ici 0 ⊆ I) (hN : 2 ≤ N) :
    lineRate L μ ν^N ∈ nearestResults L μ ν I N ↔ Selectable L μ ν := by
  constructor
  · rintro ⟨E,a,b,c,f,g,w,x,B,hl,_,hx,hh,he⟩ hi _
    by_contra! h
    have hu := nearest_strict H B hl (Ioi_subset_Ici_self.trans hI) hi h x hx
      (hh 0 (by omega)) N hN (fun i ht => nearest_move (hh i ht))
    exact ((div_lt_iff₀ (sub_pos.mpr hx)).mpr hu).ne he.symm
  intro hc
  exact unique_subset_near hI (run_mem (selectable_sharp H hc (hI (optimal_pos H).le)) N)

theorem unique_iff (H : Range L μ ν) (hI : Ici 0 ⊆ I) (hN : 2 ≤ N) :
    lineRate L μ ν^N ∈ uniqueLineResults L μ ν I N ↔ Selectable L μ ν :=
  ⟨fun h => (nearest_iff H hI hN).mp (unique_subset_near hI h),
   fun h => run_mem (selectable_sharp H h (hI (optimal_pos H).le)) N⟩

theorem selection (H : Range L μ ν) (hI : Ici 0 ⊆ I) (hN : 2 ≤ N) :
    IsLUB (uniqueLineResults L μ ν I N) (lineRate L μ ν^N) ∧
    IsLUB (nearestResults L μ ν I N) (lineRate L μ ν^N) ∧
    (lineRate L μ ν^N ∈ uniqueLineResults L μ ν I N ↔ Selectable L μ ν) ∧
    (lineRate L μ ν^N ∈ nearestResults L μ ν I N ↔ Selectable L μ ν) :=
  ⟨(exact_line H (Ioi_subset_Ici_self.trans hI) N).2,nearest_supremum H hI N,
    unique_iff H hI hN,nearest_iff H hI hN⟩

#print axioms nearest_supremum
#print axioms selection
end PL01.Family
