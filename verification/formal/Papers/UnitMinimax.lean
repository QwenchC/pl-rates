import Papers.MixedUnit
/-! The unit-PL game in every finite dimension and horizon. -/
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


theorem one_exact (H : Valid 1 ℓ) (he : 0≤e) (hd : 0<d) :
    WN d 1 1 ℓ e=L d (cut e) := by
  refine le_antisymm (by rw [first]; exact unit_upper hd ℓ he) ?_
  by_cases hu : d=1
  · subst d
    simpa [L] using nonneg 1 1 1 ℓ e
  have hw := product_lower H he hd (n:=1) (by omega)
  simpa using hw

theorem unit_bounds (H : Valid 1 ℓ) (he : 0≤e) (hn : 0<n) (hd : 2*n ≤ d) :
    (∏ j ∈ Finset.range n,L (d-2*j) (cut e)) ≤ WN d n 1 ℓ e ∧
    WN d n 1 ℓ e ≤ min (L d (cut e)*cut e^(2*n-2)) (1-(n:ℝ)/d) :=
  ⟨product_lower H he (by omega) hd,upper_many (by omega) hn (by omega) ℓ he⟩

theorem value_lower (H : Valid p ℓ) (he : 1≤e) (hd : 0<d) (n : ℕ) :
    max 0 (1-(n:ℝ)/d) ≤ WN d n p ℓ e := by
  apply max_le (nonneg _ _ _ _ _)
  rcases lt_or_ge n d with h|h
  · rw [← allequal n h]
    have h1 : cut e=1 := min_eq_right he
    rw [← h1]
    exact lower_WN H (zero_le_one.trans he) (fun _ => h1) hd h
  have hn : (d:ℝ) ≤ n := by exact_mod_cast h
  exact (sub_nonpos.mpr ((one_le_div (by positivity : (0:ℝ)<d)).mpr hn)).trans (nonneg _ _ _ _ _)

theorem value_exact (H : Valid 1 ℓ) (he : 1≤e) (hd : 0<d) (n : ℕ) :
    WN d n 1 ℓ e=max 0 (1-(n:ℝ)/d) := by
  apply le_antisymm _ (value_lower H he hd n)
  rcases le_total n d with h|h
  · have hv := value_only hd h 0 ℓ e
    rw [Nat.zero_add] at hv
    exact hv.trans (le_max_right _ _)
  rw [recovery hd h]
  exact le_max_left _ _

theorem value_sup (H : Valid p ℓ) (he : 1≤e) (n : ℕ) :
    IsLUB {r | ∃ d : ℕ, 0<d ∧ r=WN d n p ℓ e} 1 := by
  refine ⟨?_,fun r hr => ?_⟩
  · rintro _ ⟨d,_,rfl⟩
    exact at_most_one _ _ _ _ _
  by_contra! hx
  obtain ⟨j,hj⟩ := exists_nat_gt ((n:ℝ)/(1-r))
  have hd : 0<j := by exact_mod_cast lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hx.le)) hj
  have h1 : 1-(n:ℝ)/j ≤ r :=
    (le_max_right _ _).trans ((value_lower H he hd n).trans (hr ⟨j,hd,rfl⟩))
  have h2 := (div_lt_iff₀ (sub_pos.mpr hx)).mp hj
  have h3 := (le_div_iff₀ (show 0 < (j:ℝ) by positivity)).mp (sub_le_comm.mp h1)
  linarith only [h2,h3]

theorem ceiling (ℓ : ℝ) (he : 0≤e) (hd : 0<d) (hn : 0<n) :
    WN d n 1 ℓ e ≤ cut e^(2*n) := by
  by_cases h : d≤n
  · rw [recovery hd h];exact pow_nonneg (cut_nonneg he) _
  have hd' : 2≤d := by omega
  obtain ⟨k,rfl⟩ : ∃ k, d=k+2 := ⟨d-2,by omega⟩
  apply ((upper_many hd hn (by omega) ℓ he).trans (min_le_left _ _)).trans
  have hp := pow_nonneg (cut_nonneg he) (2*n-2)
  apply (mul_le_mul_of_nonneg_right (L_cap k (cut e)) hp).trans
  rw [← pow_add,show 2+(2*n-2)=2*n by omega]

end PL01.Family.Relative.OneQuery.Haar.Many
