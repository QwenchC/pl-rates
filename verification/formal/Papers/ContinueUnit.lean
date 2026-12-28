import Papers.BoundedGame
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}


theorem continue_unit (e ℓ : ℝ) (n : ℕ) (f : A → E) (hf : Measurable f) :
    ∃ P : Tree E A n, ∀ (F : Smooth E), Admissible F 1 ℓ →
      ∀ (B : Type) (_ : MeasurableSpace B) (R : B × E → E × B), legal F e R →
      ∀ a b, F.f (play F R P a b) ≤ cut e^(2*n)*F.f (f a) := by
  induction n generalizing A with
  | zero =>
    refine ⟨.finish f hf,fun F _ B _ R _ a b => ?_⟩
    simp [play]
  | succ n ih =>
    obtain ⟨P,hP⟩ := ih (fun y : A × ℝ × E => advance e (f y.1) y.2.2)
      (advance_meas e (hf.comp measurable_fst) measurable_snd.snd)
    refine ⟨.query f hf P,fun F H B m R hR a b => ?_⟩
    rw [play,Nat.mul_succ,pow_add,mul_assoc]
    exact (hP F H B m R hR _ _).trans (mul_le_mul_of_nonneg_left
      (advance_le H (hR.2 b _)) (by rw [pow_mul];exact pow_nonneg (sq_nonneg _) _))

theorem tail_bound (n : ℕ) (hr : r ∈ risks E 1 ℓ e) :
    cut e^(2*n)*r ∈ bounds E (n+1) 1 ℓ e := by
  obtain ⟨hr,A,m,μ,q,f,hμ,hq,hf,ha⟩ := hr
  have hn : 0 ≤ cut e^(2*n) := by rw [pow_mul];exact pow_nonneg (sq_nonneg _) _
  obtain ⟨P,hP⟩ := continue_unit e ℓ n (fun y : A × ℝ × E => f y.1 y.2.1 y.2.2) hf
  refine ⟨mul_nonneg hn hr,A,m,μ,.query q hq P,hμ,fun F H h0 B mB R hR b => ?_⟩
  let V := fun x => (R (b,x)).1
  have hV : reply F V 1 ℓ e :=
    ⟨H,h0,(hR.1.comp (measurable_const.prodMk measurable_id)).fst,hR.2 b⟩
  rw [ENNReal.ofReal_mul hn]
  apply le_trans _ (mul_le_mul_right (ha F V hV) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro a
  dsimp only
  rw [← ENNReal.ofReal_mul hn]
  apply ENNReal.ofReal_le_ofReal
  exact hP F H B mB R hR (a,F.f (q a),V (q a)) (R (b,q a)).2

theorem tail (d n : ℕ) (ℓ e : ℝ) :
    WN d (n+1) 1 ℓ e ≤ W d 1 ℓ e*cut e^(2*n) := by
  let a := cut e^(2*n)
  have hn : 0 ≤ a := by unfold a;rw [pow_mul];exact pow_nonneg (sq_nonneg _) _
  have h1 : (1:ℝ) ∈ risks (Space d) 1 ℓ e := by
    rw [← commutes]
    exact trivial_bound _ _ _ _ _
  rcases hn.eq_or_lt with h|h
  · have h2 := min_le (tail_bound n h1)
    change WN d (n+1) 1 ℓ e ≤ a*1 at h2
    change _≤_*a
    rw [← h] at h2 ⊢
    simpa using h2
  apply (div_le_iff₀ h).mp
  apply le_csInf ⟨1,h1⟩
  intro r hr
  rw [div_le_iff₀ h,mul_comm r]
  exact min_le (tail_bound n hr)

end PL01.Family.Relative.OneQuery.Haar.Many
