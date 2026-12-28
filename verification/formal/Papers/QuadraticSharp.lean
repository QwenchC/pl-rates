import Papers.QuadraticSlice
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Quadratic
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {F G : Smooth E} {x y : E} {c : ℝ} {V : ℕ → E} {R : E → E}

open Metric Submodule
variable {A : E →ₗ[ℝ] E}
variable {q : ℝ} {o : E} {N : ℕ}

open PL01.Family.Lift
variable (J : D →ₗᵢ[ℝ] E)

lemma slice_bound (Q : Hessian F A) (H : Valid p ℓ) (hp : PL F p)
    (hn : ∀ z, 0≤F.f z) (hh : 0≤h) (he : 0≤e) (he' : e≤1)
    (hr : ∀ x, ∃ u, J u=F.g x) (hc : ∀ v, p*‖J v‖^2≤⟪A (J v),J v⟫)
    (hy : Step F.g h e x y) : F.f y ≤ (bench p h e)^2*F.f x := by
  have H' : Valid p p := ⟨H.hp,H.hp',by linarith only [H.hp],le_rfl⟩
  have hu := (sharp (E:=D) H' he h).1 (slice J F)
    (slice_pl J hr hp) (slice_strong J Q hc) (fun u => hn (J u))
  have hg : ‖project J (F.g x)‖=‖F.g x‖ := by
    obtain ⟨v,hv⟩ := hr x
    rw [← hv,back,J.norm_map]
  have hs : Step (slice J F).g h e (project J x) (project J y) := by
    rw [Step,(slice_mem J Q hr x).2,hg,← map_smul,← map_sub,← map_sub]
    exact (project_bound _ _).trans hy
  specialize hu _ _ hs
  rw [strong_all H' (fun hi => lt_irrefl _ hi.hl') hh he he',
    (slice_mem J Q hr x).1,(slice_mem J Q hr y).1] at hu
  exact hu

theorem bound (Q : Hessian F A) (H : Valid p ℓ) (hp : PL F p)
    (hl : Strong F ℓ) (hn : ∀ z, 0≤F.f z) (hh : 0≤h) (he : 0≤e) (he' : e≤1)
    (hy : Step F.g h e x y) : F.f y ≤ (bench p h e)^2*F.f x := by
  obtain ⟨o,ho,_⟩ := growth H.hp hp hl hn 0
  refine slice_bound (support A).subtypeₗᵢ Q H hp hn hh he he' ?_
    (fun v => coercive Q H.hp hp hl hn ho v.property) hy
  intro u
  exact ⟨⟨_,range_mem Q (u-o)⟩,show A (u-o)=F.g u by rw [difference Q,min_grad hn ho,sub_zero]⟩

theorem scalar (H : Valid p ℓ) (hh : 0≤h) (he : 0≤e) (he' : e<1) :
    Bound ℝ p ℓ h e ((bench p h e)^2) := by
  rcases hh.eq_or_lt with hz|ht
  · subst h
    rw [← strong_all (show Valid p p from ⟨H.hp,H.hp',by linarith only [H.hp],le_rfl⟩)
      (fun hi => lt_irrefl _ hi.hl') le_rfl he he'.le,negative
        (show Valid p p from ⟨H.hp,H.hp',by linarith only [H.hp],le_rfl⟩) le_rfl he,
        ← negative H le_rfl he]
    exact (sharp H he 0).1
  exact line_bound H ht he he'

theorem extremal (H : Valid p ℓ) (h : ℝ) (he : 0≤e) :
    ∃ s : ℝ, ∃ (F : Smooth ℝ) (v : ℕ → ℝ), Hessian F (s • LinearMap.id) ∧ PL F p ∧ Strong F ℓ ∧ (∀ x, 0 ≤ F.f x) ∧
      (∃ x, F.f x=0) ∧ 0 < F.f (v 0) ∧ (∀ i, Reading F.g h e (v i) (v (i+1))) ∧
      ∀ i, F.f (v i)=((bench p h e)^2)^i * F.f (v 0) := by
  obtain ⟨s,t,hp,hs,ht,hb⟩ : ∃ s t, p ≤ s ∧ s≤1 ∧ |t-1|≤e ∧ (bench p h e)^2=(1-h*t*s)^2 := by
    rcases le_total (left p h e) (right h e) with h1|h1
    · refine ⟨1,1+e,H.hp',le_rfl,by simp [abs_of_nonneg he],?_⟩
      rw [bench,max_eq_right h1,right]
      ring
    refine ⟨p,1-e,le_rfl,H.hp',by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg he],?_⟩
    rw [bench,max_eq_left h1,left]
  have hs' := H.hp.trans_le hp
  let F := quad ℝ hs'.le hs
  let v := fun i : ℕ => (step F (h*t))^[i] 1
  refine ⟨s,F,v,fun x z => show s • (x+z)=s • x+s • z from smul_add _ _ _,quad_pl _ _ hp,strong_quad _ _ (H.hl'.trans hp),?_,?_,?_,?_,?_⟩
  · intro x
    change 0 ≤ s/2*‖x‖^2; positivity
  · exact ⟨0,by change s/2*‖(0:ℝ)‖^2=0;simp⟩
  · change 0 < s/2*‖(1:ℝ)‖^2
    simpa using hs'
  · intro i
    refine ⟨t • F.g (v i),?_,?_⟩
    · rw [show t • F.g (v i)-F.g (v i)=(t-1) • F.g (v i) by module,
        norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    · unfold v
      rw [smul_smul,Function.iterate_succ_apply',step]
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have hv : v (i+1)=step F (h*t) (v i) := Function.iterate_succ_apply' _ _ _
    have hs'' : F.f (v (i+1))=(1-h*t*s)^2 * F.f (v i) := by
      rw [hv];exact quad_step hs'.le hs _ _
    rw [hs'',ih,← hb,pow_succ' _ i,mul_assoc]

end Relative.Quadratic
end PL01.Family
