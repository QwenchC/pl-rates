import Papers.RaftOrthogonal
open Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.TwoQuery
open Oracle Interp
set_option maxHeartbeats 1800000
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {p H k Q : ℝ}

/-- In infinite dimension each of the three new unit vectors can be chosen
perpendicular to a finite set of earlier transcript vectors. -/
theorem Covered.infinite (C : Covered p H k Q) (M : Alg E) (h : ¬FiniteDimensional ℝ E) :
    ∃ G : Smooth E, Lift.convexPL p G ∧ G.f 0=H ∧ Q*H ≤ G.f (query G M 2) := by
  obtain ⟨A,hA,hx⟩ := outside h {M []} (by simp)
  let u : ℝ × E := (H,k • A)
  let Y := M [u]
  let t := ⟪A,Y⟫
  obtain ⟨F,a,b,hf,hi,hg,hg',hq⟩ := C t
  obtain ⟨B,hB,ho⟩ := outside h {M [],A,Y} (by simp)
  let Z := M [u,(F.f (t • ax 0),a • A+b • B)]
  obtain ⟨D,hD,hc⟩ := outside h {M [],A,Y,B,Z} (by simp)
  obtain ⟨J,ja,jb,jc⟩ := embed3 hA hB hD (ho A (by simp)) (hc A (by simp)) (hc B (by simp))
  refine answer M J F hf hi hg hg' hq ?_ ?_ ?_
  · ext i
    rw [coordinate]
    fin_cases i
    · change ⟪J (ax 0),M []⟫ = 0
      rw [ja];exact hx _ (by simp)
    · change ⟪J (ax 1),M []⟫ = 0
      rw [jb];exact ho _ (by simp)
    · change ⟪J (ax 2),M []⟫ = 0
      rw [jc];exact hc _ (by simp)
  · rw [ja]
    change Lift.project J Y = t • ax 0
    ext i
    rw [coordinate]
    fin_cases i
    · change ⟪J (ax 0),Y⟫ = (t • ax 0) 0
      rw [ja]
      simp [t,ax]
    · change ⟪J (ax 1),Y⟫ = (t • ax 0) 1
      rw [jb,ho Y (by simp)]
      simp [ax]
    · change ⟪J (ax 2),Y⟫ = (t • ax 0) 2
      rw [jc,hc Y (by simp)]
      simp [ax]
  · rw [jc,ja,jb]
    exact hc Z (by simp)

end PL01.Family.TwoQuery
