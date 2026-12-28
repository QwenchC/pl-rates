import Family.IPProject
/-! Finite linear interpolation tests in the unit case. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp


variable {F : Smooth E} {S : Set (Site E)} {ℓ : ℝ}

structure Walls (ℓ : ℝ) (S : Set (Site E)) : Prop where
  rest : ∀ s ∈ S, s.rest = 0
  normal : ∀ s ∈ S, ∀ t ∈ S, ⟪s.g, t.y-s.y⟫ ≤ 0
  same : 0 < ℓ → ∀ s ∈ S, ∀ t ∈ S, s.y=t.y

lemma walls_of_unit (H : Realizes F 1 ℓ S) : Walls ℓ S := by
  have h : UnitCase.Valid F := ⟨H.2.1, fun x => H.2.2.1.1 (mem_range_self x)⟩
  have he (s : Site E) (hs : s ∈ S) : F.f s.y=0 := by
    rw [Site.y,← (H.2.2.2 s hs).2]
    exact (h.eqs _).2
  constructor
  · intro s hs
    obtain ⟨hf,hg⟩ := H.2.2.2 s hs
    rw [Site.rest,←hf,←hg]
    linarith only [(h.eqs s.x).1]
  · intro s hs t ht
    change ⟪s.g,t.y-(s.x-s.g)⟫ ≤ 0
    rw [←(H.2.2.2 s hs).2]
    exact h.normal _ (he t ht)
  · intro hl s hs t ht
    have hg : F.g t.y=0 := norm_eq_zero.mp (by nlinarith only [(h.eqs t.y).1,he _ ht])
    have hi := H.1 t.y s.y
    rw [he _ ht,he _ hs,hg,inner_zero_left] at hi
    have hr : ‖s.y-t.y‖^2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith only [hi]) (show 0 < ℓ/2 by positivity)
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [hr]))

namespace Walls

def region (ℓ : ℝ) (S : Set (Site E)) : Set (E × ℝ) :=
  {u | u.2=0 ∧ (∀ s ∈ S, ⟪s.g, u.1-s.y⟫ ≤ 0) ∧
    (0 < ℓ → ∀ s ∈ S, u.1=s.y)}

omit [CompleteSpace E] in
lemma rules (W : Walls ℓ S) : Rules 1 0 S (region ℓ S) where
  first s hs := ⟨by simp [Site.lift,W.rest _ hs],fun _ ht => W.normal _ ht _ hs,
    fun hl _ ht => W.same hl _ hs _ ht⟩
  nn u hu := by simp [energy,hu.1]
  contact s hs := by
    rw [support_iff]
    intro v hv
    simpa [Site.lift,energy,hv.1,W.rest s hs] using hv.2.1 s hs
  midpoint u hu v hv := by
    refine ⟨by simp [half,hu.1,hv.1], ?_, ?_⟩
    · intro s hs
      have e : (half u v).1-s.y =
          (1/2:ℝ) • (u.1-s.y)+(1/2:ℝ) • (v.1-s.y) := by
        simp only [half,Prod.fst_add,Prod.smul_fst]
        module
      rw [e,inner_add_right,real_inner_smul_right,real_inner_smul_right]
      linarith only [hu.2.1 s hs,hv.2.1 s hs]
    · intro hl s hs
      simp only [half,Prod.fst_add,Prod.smul_fst,hu.2.2 hl _ hs,hv.2.2 hl _ hs]
      module
  step u hu n := ⟨u,hu,by simp [Next, energy,hu.1]⟩

theorem interpolant (W : Walls ℓ S) (hs : S.Nonempty) (hl : ℓ ≤ 1) :
    ∃ F : Smooth E, Realizes F 1 ℓ S := by
  have hm : (0:ℝ) ≤ 1/2 := by norm_num
  let M := W.rules.model hs hm
  have ht (x : E) : (M.pt x).2=0 := by
    have hh : region ℓ S ⊆ {u : E × ℝ | u.2=0} := fun _ h => h.1
    exact closure_minimal hh (isClosed_eq continuous_snd continuous_const) (M.mem x)
  have he (x : E) : (smooth M).f x = ‖x-(M.pt x).1‖^2/2 := by
    change energy 0 (M.pt x) + _=_
    simp [energy,ht]
  have hp : PL (smooth M) 1 := by
    intro x
    rw [he]
    change _ ≤ ‖x-(M.pt x).1‖^2
    linarith
  refine ⟨smooth M,?_,hp,to_target zero_lt_one hp (M.nonneg W.rules.closed_nn),
    fun _ h => W.rules.reproduce hs hm h⟩
  intro x y
  rcases le_or_gt ℓ 0 with hneg|hpos
  · have h := lower M x y
    change _ + (- (0:ℝ)/(1-0))/2*‖y-x‖^2 ≤ _ at h
    linarith only [h,mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg ‖y-x‖)]
  · obtain ⟨s,h⟩ := hs
    have hz (z : E) : (M.pt z).1=s.y := by
      have hh : region ℓ S ⊆ {u : E × ℝ | u.1=s.y} := fun _ hu => hu.2.2 hpos _ h
      exact closure_minimal hh (isClosed_eq continuous_fst continuous_const) (M.mem z)
    rw [he,he]
    change _+⟪x-(M.pt x).1,y-x⟫+_ ≤ _
    rw [hz,hz,show y-s.y=x-s.y+(y-x) by abel,norm_add_sq_real]
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg ‖y-x‖)]

end Walls

theorem unit_interpolation (hl : ℓ ≤ 1) (hs : S.Nonempty) :
    (∃ F : Smooth E, Realizes F 1 ℓ S) ↔ Walls ℓ S :=
  ⟨fun ⟨_,h⟩ => walls_of_unit h,fun w => w.interpolant hs hl⟩
