import Papers.TwoMinima
import Family.Selection
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Search
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {L μ ν : ℝ} {f : E → ℝ} {g : E → E} {I : Set ℝ} {N : ℕ}

/-- Uniqueness is tested only at the steps used by this finite run. -/
def finiteUnique (L μ ν : ℝ) (I : Set ℝ) (N : ℕ) : Set ℝ :=
  {y | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (f : E → ℝ) (g : E → E) (z : ℝ) (x : ℕ → E),
    Objective f g L μ z ∧ Lower f g ν ∧ IsGLB (Set.range f) z ∧ z < f (x 0) ∧
      (∀ i<N, ∀ u, LineMove f g I (x i) u ↔ u=x (i+1)) ∧
        y=(f (x N)-z)/(f (x 0)-z)}

lemma restrict_unique : uniqueLineResults L μ ν I N ⊆ finiteUnique L μ ν I N := by
  rintro _ ⟨A,a,b,c,f,g,z,x,H,hl,hz,hi,ha,rfl⟩
  exact ⟨A,a,b,c,f,g,z,x,H,hl,hz,hi,fun i _ => ha i,rfl⟩

lemma nearest (hI : Ici 0 ⊆ I) : finiteUnique L μ ν I N ⊆ nearestResults L μ ν I N := by
  rintro _ ⟨A,a,b,c,f,g,z,x,H,hl,hz,hi,ha,rfl⟩
  exact ⟨A,a,b,c,f,g,z,x,H,hl,hz,hi,fun i hs => unique_nearest (hI self_mem_Ici) (ha i hs),rfl⟩

lemma arbitrary_attainment (H : Range L μ ν) (hI : Ici 0 ⊆ I) (N : ℕ) :
    IsGreatest (lineResults L μ ν I N) (lineRate L μ ν^N) := by
  have pos := Ioi_subset_Ici_self.trans hI
  refine ⟨?_,(exact_line H pos N).1.1⟩
  by_cases h : 0≤ν ∨ μ=L
  · exact unique_sub N (run_mem (Remote.plane_run H (pos (optimal_pos H)) h) N)
  push Not at h
  obtain ⟨f,g,x,B,hL,⟨u,hu⟩,hx,ht,hh⟩ := Ties.farther H (H.hp'.lt_of_ne h.2) h.1
  refine ⟨Remote.Four,inferInstance,inferInstance,inferInstance,f,g,0,x,B,hL,
    IsLeast.isGLB ⟨⟨u,hu⟩,by rintro _ ⟨w,rfl⟩;exact B.lower w⟩,hx,?_,?_⟩
  · intro i _
    obtain ⟨t,hl,he,_,hs,hf⟩ := (hh i).2
    refine ⟨t,hI (ht.trans hl).le,he.symm,?_⟩
    intro r _
    by_cases hr : r=optimal L μ ν
    · rw [hr,hs]
    by_cases hr' : r=t
    · rw [hr',he]
    exact (hf r hr hr').le
  rw [(hh N).1,sub_zero,sub_zero,mul_div_cancel_right₀ _ hx.ne']

theorem all_rules (H : Range L μ ν) (hI : Ici 0 ⊆ I) (N : ℕ) :
    IsGreatest (lineResults L μ ν I N) (lineRate L μ ν^N) ∧
    IsLUB (finiteUnique L μ ν I N) (lineRate L μ ν^N) ∧
    IsLUB (nearestResults L μ ν I N) (lineRate L μ ν^N) := by
  have he := exact_line H (Ioi_subset_Ici_self.trans hI) N
  have hn := nearest_supremum H hI N
  exact ⟨arbitrary_attainment H hI N,⟨fun _ h => hn.1 (nearest hI h),
    fun _ h => he.2.2 (fun _ hh => h (restrict_unique hh))⟩,hn⟩

theorem finite_iff (H : Range L μ ν) (hI : Ici 0 ⊆ I) (hN : 2≤N) :
    lineRate L μ ν^N∈finiteUnique L μ ν I N ↔ Selectable L μ ν :=
  ⟨fun h => (nearest_iff H hI hN).mp (nearest hI h),
   fun h => restrict_unique ((unique_iff H hI hN).mpr h)⟩

end PL01.Family.Search
