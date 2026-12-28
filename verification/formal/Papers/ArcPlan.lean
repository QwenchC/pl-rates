import Papers.DelayRoute
/-! The bounded-depth program after eliminating the auxiliary clock. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open Arcs (Chain)
open scoped Classical
variable [FiniteDimensional ℝ E] {A : E × ℝ} {Λ : Finset (E × ℝ)} {H : Trace P δ}

def Motion (P : Arena E ι) (X : ℝ → E) (s t : ℝ) : Prop :=
  s=t ∨ StepLine X s t ∨ ∃ d, StepArc P X d s t

def Plan (P : Arena E ι) (X : ℝ → E) (k : ℕ) :=
  ∃ p t, 0 ≤ p ∧ p ≤ t ∧ t ≤ P.T ∧ (∀ r ∈ Icc (0:ℝ) p, X r=P.x) ∧
    (p=t ∨ StepLine X p t) ∧ Chain (Motion P X) k t P.T

lemma delay_chain (k : ℕ) (hs : t ≤ s) (h : Chain (Piece P X 0) k s r) :
    Chain (Motion P (Delay.delay P X t)) k s r := by
  induction k generalizing s r with
  | zero => exact h
  | succ k ih =>
    rw [Chain] at h ⊢
    rcases h with e|⟨u,v,h1,h2,h3,h4,h5,h6⟩
    · exact .inl e
    have hu := hs.trans h1
    refine .inr ⟨u,v,h1,h2,h3,ih hs h4,?_,ih (hu.trans h2) h6⟩
    rcases h5 with e|⟨x,hx,he⟩|⟨A,_,hd,hb,x,y,ho,hf⟩
    · exact .inl e
    · refine .inr (.inl ⟨x,hx,fun q hq => ?_⟩)
      rw [Delay.rest hu,Delay.rest (hu.trans hq.1),he q hq]
    refine .inr (.inr ⟨P.dial A 0,hd,hb,x,y,ho,fun q hq => ?_⟩)
    rw [Delay.rest hu,Delay.rest (hu.trans hq.1),hf q hq]

lemma full_series (h : P.Route X 0) : ∃ Y, P.Route Y 0 ∧ Series P Y 0 := by
  rcases lt_or_ge ‖P.y-P.x‖ P.T with e|e
  · exact unrelaxed h e
  refine ⟨X,h,P.T,P.finish,?_,Chain.refl _ _ _⟩
  intro u hu
  have h1 := h.2.2.1 _ P.beginAt u hu
  have h2 := h.2.2.1 u hu _ P.finish
  rw [sub_zero,abs_of_nonneg hu.1,h.1] at h1
  rw [abs_of_nonneg (sub_nonneg.mpr hu.2),h.2.1] at h2
  rw [h.2.1]
  exact le_antisymm (by linarith) (by linarith [norm_sub_le_norm_sub_add_norm_sub P.y (X u) P.x])

theorem finite_plan (h : P.Route X 0) : ∃ Y, P.Route Y 0 ∧ Plan P Y (P.count+1) := by
  obtain ⟨Y,hy,t,ht,he,hc⟩ := full_series h
  obtain ⟨h1,h2⟩ := Delay.in_time hy ht
  exact ⟨Delay.delay P Y t,Delay.valid hy ht he,_,t,h1,h2,ht.2,
    fun _ hu => Delay.waits hu.2,h2.eq_or_lt.imp_right (fun h => Delay.line h),
    delay_chain _ le_rfl hc⟩

end PL01.Family.Interp.Billiard
