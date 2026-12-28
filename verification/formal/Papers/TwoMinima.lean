import Papers.Exclude
/-! Paper I, Theorem on global line search, part (iv). A single trajectory for every horizon. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q : ℝ} 
variable {K L : ℝ}
variable {σ ε : ℝ}
variable [CompleteSpace V] {W : V →L[ℝ] E}
open ContinuousLinearMap

open Remote
def Two (p ℓ H Q : ℝ) : Prop :=
  ∃ (F : Smooth Four) (x : ℕ → Four), Admissible F p ℓ ∧ 0 < F.f (x 0) ∧
    ∀ i : ℕ, F.f (x i) = Q^i * F.f (x 0) ∧ ∃ t : ℝ, H < t ∧
      step F t (x i)=x (i+1) ∧ step F H (x i) ≠ x (i+1) ∧
      F.f (step F H (x i))=F.f (x (i+1)) ∧
      ∀ s : ℝ, s ≠ H → s ≠ t → F.f (x (i+1)) < F.f (step F s (x i))

lemma two (hi : Interior p ℓ) (hl : ℓ < 0) :
    Two p ℓ (bestStep p ℓ) (optimum p ℓ) := by
  have hm : 0 < (param hi).m := div_pos (neg_pos.mpr hl) (by linarith : 0 < 1-ℓ)
  have hh := window_exists (param hi) hm (by rw [param_lower];exact ⟨hi.hl,hl⟩)
  rw [param_p,param_lower,show starStep (param hi)=bestStep p ℓ by rw [bestStep,dite_eq_left hi],
    show optimumAt (param hi)=optimum p ℓ from (optimum_interior hi).symm] at hh
  obtain ⟨D⟩ := hh
  obtain ⟨C⟩ := D.build
  refine ⟨C.model,C.site,C.admissible,?_,fun i => ⟨?_,C.farStep i,C.order i,?_,?_,?_,?_⟩⟩
  · change 0 < C.f (C.site 0)
    rw [(C.center 0).1,pow_zero]
    exact mul_pos (by norm_num) D.start
  · change C.f _= _ * C.f _
    rw [(C.center i).1,(C.center 0).1,pow_zero]
    ring
  · rw [C.as_step,C.arrive]
  · rw [C.as_step]
    exact fun h => (C.order i).ne (C.inject i (h.trans (C.arrive i).symm))
  · rw [C.as_step];exact C.test_exact i
  intro s hs hs'
  rw [C.as_step]
  exact C.exact_two i hs hs'

variable {μ ν : ℝ}

theorem farther (A : Range L μ ν) (hp : μ < L) (hl : ν < 0) :
    ∃ (f : Four → ℝ) (g : Four → Four) (x : ℕ → Four),
      Objective f g L μ 0 ∧ Lower f g ν ∧ (∃ u, f u=0) ∧ 0 < f (x 0) ∧
      0 < optimal L μ ν ∧ ∀ i : ℕ, f (x i)=lineRate L μ ν^i*f (x 0) ∧
      ∃ t : ℝ, optimal L μ ν < t ∧ gd t g (x i)=x (i+1) ∧
        gd (optimal L μ ν) g (x i) ≠ x (i+1) ∧ f (gd (optimal L μ ν) g (x i))=f (x (i+1)) ∧
        ∀ s : ℝ, s ≠ optimal L μ ν → s ≠ t → f (x (i+1)) < f (gd s g (x i)) := by
  have hL := A.pos
  have hν := div_neg_of_neg_of_pos hl hL
  have hi : Interior (μ/L) (ν/L) :=
    ⟨A.valid.hp,(div_lt_one hL).mpr hp,A.valid.hl,hν.trans A.valid.hp⟩
  obtain ⟨F,x,B,hx,hh⟩ := two hi hν
  obtain ⟨u,hu⟩ := B.attains
  refine ⟨_,_,x,scale_obj hL B.pl B.nn,scale_lower hL B.lower,⟨u,by rw [hu,mul_zero]⟩,
    mul_pos hL hx,optimal_pos A,fun i => ?_⟩
  obtain ⟨hv,t,ht,h1,h2,h3,h4⟩ := hh i
  refine ⟨by rw [hv,lineRate,mul_left_comm],t/L,(div_lt_div_iff_of_pos_right hL).mpr ht,?_,
    ?_,?_,?_⟩
  · rw [unscale hL,div_mul_cancel₀ _ hL.ne',h1]
  · rw [optimal,unscale hL,div_mul_cancel₀ _ hL.ne'];exact h2
  · rw [optimal,unscale hL,div_mul_cancel₀ _ hL.ne',h3]
  intro s hs hs'
  rw [unscale hL]
  exact mul_lt_mul_of_pos_left (h4 _ (fun h => hs ((eq_div_iff hL.ne').mpr h))
    (fun h => hs' ((eq_div_iff hL.ne').mpr h))) hL

end PL01.Family.Ties
