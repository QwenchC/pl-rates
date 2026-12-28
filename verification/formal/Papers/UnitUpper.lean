import Papers.GuessBound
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


lemma displaced (k : ℕ) (ℓ : ℝ) (he : 0≤e) (hq : e<q) (hq' : q≤1) :
    W (k+2) 1 ℓ e ≤ L (k+2) q+2*((q-e)^2/23) := by
  have hd : finrank ℝ (Space (k+2))=k+2 := by simp [Space]
  have hu := (EuclideanSpace.basisFun (Fin (k+2)) ℝ).norm_eq_one 0
  have ht : 0<(q-e)^2/23 := div_pos (sq_pos_of_pos (sub_pos.mpr hq)) (by norm_num)
  have ht' : (q-e)^2/23 ≤ 1 := by nlinarith [show 0≤q-e by linarith,show q-e≤1 by linarith]
  exact csInf_le (finite_below _ _ _ _)
    (attainable hd hu ht ht' he (hq.le.trans hq') (by nlinarith) _)

lemma unit_interior (k : ℕ) (ℓ : ℝ) (he : 0≤e) (he' : e<1) :
    W (k+2) 1 ℓ e ≤ L (k+2) e := by
  have ev : ∀ᶠ q in 𝓝[>] e, e < q ∧ q ≤ 1 :=
    eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds he'))
  cases k with
  | zero =>
    let f := fun q => Ltwo q+2*((q-e)^2/23)
    have ht : Tendsto f (𝓝[>] e) (𝓝 (f e)) :=
      (by unfold f Ltwo;fun_prop : Continuous f).continuousWithinAt
    have h : W 2 1 ℓ e ≤ f e := by
      apply ge_of_tendsto ht
      filter_upwards [ev] with q hq
      have hx := displaced 0 ℓ he hq.1 hq.2
      rw [L_two (he.trans hq.1.le) hq.2] at hx
      exact hx
    rw [L_two he he'.le]
    simpa [f] using h
  | succ k =>
    let f := fun q => L (k+3) e+(q^2-e^2)+2*((q-e)^2/23)
    have ht : Tendsto f (𝓝[>] e) (𝓝 (f e)) :=
      (by unfold f;fun_prop : Continuous f).continuousWithinAt
    have h : W (k+3) 1 ℓ e ≤ f e := by
      apply ge_of_tendsto ht
      filter_upwards [ev] with q hq
      exact (displaced (k+1) ℓ he hq.1 hq.2).trans (add_le_add
        (charge_hi k he hq.1.le) le_rfl)
    simpa [f] using h

theorem unit_upper (hd : 0<d) (ℓ : ℝ) (he : 0≤e) :
    W d 1 ℓ e ≤ L d (cut e) := by
  rcases lt_or_ge e 1 with he'|he'
  · rw [cut,min_eq_left he'.le]
    match d with
    | 0 => omega
    | 1 =>
      rw [← first,recovery hd le_rfl]
      exact L_nonneg _ _
    | k+2 => exact unit_interior k ℓ he he'
  have hu := value_only hd hd 0 ℓ e
  rw [Nat.zero_add,first,Nat.cast_one] at hu
  rw [cut,min_eq_right he',L_one _ hd]
  exact hu

theorem upper_many (hd : 0<d) (hn : 0<n) (hn' : n≤d) (ℓ : ℝ) (he : 0≤e) :
    WN d n 1 ℓ e ≤ min (L d (cut e)*cut e^(2*n-2)) (1-(n:ℝ)/d) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [show 2*(n+1)-2=2*n by omega,le_min_iff]
  refine ⟨(tail d n ℓ e).trans (mul_le_mul_of_nonneg_right (unit_upper hd ℓ he)
    (pow_nonneg (cut_nonneg he) _)),?_⟩
  simpa only [Nat.zero_add] using value_only hd hn' 0 ℓ e

end PL01.Family.Relative.OneQuery.Haar.Many
