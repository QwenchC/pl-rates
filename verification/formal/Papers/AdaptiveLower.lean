import Papers.AfterQuery
/-! A posterior lower bound for a full adaptive tree. Only integrals over compact
groups and nonnegative Fubini are used, even for unbounded queries. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}

open Submodule Sphere
variable {u v x y b w g : E} {F : Smooth E} {τ z c q : ℝ}

variable {K H J : Submodule ℝ E} {T S : Rot E}

open scoped Classical
variable {a s l : E} {t : ℝ}

variable {one : Bool} {Z : Memory E}


set_option maxHeartbeats 1000000 in
theorem adaptive (he : 0≤e) (he' : e≤1) (hw : one=true → e=1)
    (P : Tree E A n) (a : A) (T : Rot E) (H : Sound g K Z)
    (hn : need one n (finrank ℝ K)) :
    ENNReal.ofReal (‖Z.2.1‖^2/2*credit one e n (finrank ℝ K)) ≤
    meanFree K (frameRisk one e g P a Z) T := by
  induction n generalizing A K Z T with
  | zero =>
    cases P with
    | finish f hf =>
      rw [credit,mul_one]
      exact last_lower H f hf a T one e
  | succ n ih =>
    cases P with
    | query q hq P =>
      by_cases hs : Z.2.1=0
      · simp [hs]
      obtain ⟨k,hd⟩ : ∃ k, finrank ℝ K=k+2 := ⟨finrank ℝ K-2,by have := (need_succ hn).1;omega⟩
      let f := frameRisk one e g (.query q hq P) a Z
      have hf : Measurable f := frame_meas _ _ _ _ _ _
      let x := act T (q a)
      let c := credit one e n (nextRank one (k+2))
      have hc : 0≤c := credit_nn _ _ _ _
      rw [hd,credit,← insert_hold K x hf T]
      apply (axis_scaled H hs hd he he' x hc).trans
      apply lintegral_mono
      intro R
      dsimp only
      let y := act (R:Rot E) x
      let W := update one e Z y
      change ENNReal.ofReal (‖Z.2.1‖^2/2*chargeAt e Z y*c) ≤ beforeQuery K x f T R
      by_cases hr : 0 < chargeAt e Z y
      · obtain ⟨hsq,hv,J,hJ,hy,H',hd'⟩ := posterior he he' hw H hs hd hr
        have h₁ : need one n (finrank ℝ J) := by
          rw [hd',← hd]; exact (need_succ hn).2
        apply remaining R hJ hy hf
        intro V
        let S := (R:Rot E)*(V:Rot E)*T
        have hy' : act S (q a)=y := rot_query T R _ V
        let a' := (a,‖y+g‖^2/2,(act S).symm (y+g-W.2.1))
        have h₂ := ih P a' S H' h₁
        have h₃ : meanFree J f S=meanFree J (frameRisk one e g P a' W) S :=
          lintegral_congr (fun L => after_query P q hq a hy' hy H' hv L)
        rw [hd',hsq] at h₂
        change _ ≤ meanFree J f S
        rw [h₃,show ‖Z.2.1‖^2/2*chargeAt e Z y*c =
          ‖Z.2.1‖^2*chargeAt e Z y/2*c by ring]
        exact h₂
      have hh : ‖Z.2.1‖^2/2*chargeAt e Z y*c ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hr)) hc
      rw [ENNReal.ofReal_of_nonpos hh]
      exact bot_le

theorem integrated (he : 0≤e) (he' : e≤1) (hw : one=true → e=1)
    (P : Tree E A n) (a : A) (hg : ‖g‖^2=2) (hn : need one n (finrank ℝ E)) :
    ENNReal.ofReal (credit one e n (finrank ℝ E)) ≤
      ∫⁻ T,frameRisk one e g P a (init g) T ∂avg E := by
  apply unconditional (frame_meas _ _ _ _ _ _)
  intro T
  have hd : need one n (finrank ℝ (⊤ : Submodule ℝ E)) := by simpa
  have h := adaptive he he' hw P a T (init_ok g) hd
  simpa only [finrank_top,init,hg,show (2:ℝ)/2=1 by norm_num,one_mul] using h

end PL01.Family.Relative.OneQuery.Haar.Many
