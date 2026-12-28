import Papers.UnitMinimax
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


lemma L_limit (he : 0≤e) (he' : e≤1) :
    Tendsto (fun k : ℕ => L (k+3) e) atTop (𝓝 (e^2)) := by
  have h : Tendsto (fun k : ℕ => e^2-1/((k:ℝ)+3)) atTop (𝓝 (e^2-0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop))
  rw [sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
  · intro k
    change e^2-1/((k:ℝ)+3) ≤ L (k+1+2) e
    rw [L_def (k+1)]
    have hv := lower_moment (k+1) he he'
    rw [Nat.cast_succ,show (k:ℝ)+1+2=k+3 by ring] at hv
    exact hv
  exact fun k => L_cap (k+1) _

lemma credit_limit (he : 0≤e) (he' : e≤1) (n : ℕ) :
    Tendsto (fun k : ℕ => credit false e n (k+2*n+3)) atTop (𝓝 (e^(2*n))) := by
  induction n with
  | zero => simp [credit]
  | succ n ih =>
    have h := (L_limit he he').comp (tendsto_add_atTop_nat (2*(n+1)))
    have hv := h.mul ih
    rw [← pow_add,show 2+2*n=2*(n+1) by omega] at hv
    apply hv.congr
    intro k
    dsimp only [Function.comp_apply]
    rw [credit,show nextRank false (k+2*(n+1)+3)=k+2*n+3 by
      unfold nextRank;simp;omega]

theorem unit_sup (H : Valid 1 ℓ) (he : 0≤e) (hn : 0<n) :
    IsLUB {r | ∃ d : ℕ, 0<d ∧ r=WN d n 1 ℓ e} (cut e^(2*n)) := by
  refine ⟨?_,fun r hr => ?_⟩
  · rintro _ ⟨d,hd,rfl⟩
    exact ceiling _ he hd hn
  apply le_of_tendsto (credit_limit (cut_nonneg he) (cut_le e) n)
  filter_upwards with k
  have hd : 0<k+2*n+3 := by omega
  exact (lower_WN H he (one:=false) (by simp) hd (n:=n)
    (by change 2*n ≤ _;omega)).trans (hr ⟨_,hd,rfl⟩)

lemma unit_step (H : Valid 1 ℓ) (he : 0≤e) (he' : e<1) (B : Best 1 ℓ e h) :
    factorSq 1 ℓ h e=e^2 := by
  have hi : ¬Interior 1 ℓ := fun h => lt_irrefl _ h.hp'
  have ht := (unique_best H he he').unique B (edge_best H hi he he')
  rw [strong_all H hi B.1.le he he'.le,ht,show scStep 1 e=1 by
    unfold scStep;rw [show 1+e+1*(1-e)=2 by ring];norm_num,bench,Relative.left,Relative.right]
  rw [show 1-1*(1-e)*1=e by ring,show 1-1+1*e=e by ring,max_self]

theorem one_sup (H : Valid p ℓ) (he : 0≤e) (he' : e<1) (B : Best p ℓ e h) :
    IsLUB {r | ∃ d : ℕ, 0<d ∧ r=W d p ℓ e} (factorSq p ℓ h e) := by
  rcases H.hp'.lt_or_eq with hp|h₁
  · exact supremum H hp he he' B
  subst p
  rw [unit_step H he he' B]
  simpa only [first,cut,min_eq_left he'.le,Nat.mul_one] using unit_sup H he (show 0<1 by decide)

end PL01.Family.Relative.OneQuery.Haar.Many
