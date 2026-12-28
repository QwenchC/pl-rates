import Papers.Trim
/-! A Borel unit-vector selector for every nonzero projected space.
The construction tests a fixed finite basis. -/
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


lemma finite_select (f : Fin d → E) (s : Finset (Fin d)) :
    ∃ U : Proj E → E, Measurable U ∧ ∀ P, (∃ i ∈ s,P (f i)≠0) →
      ∃ i ∈ s,P (f i)≠0 ∧ U P=P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,measurable_const,fun _ he => by simp at he⟩
  | @insert i s hi ih =>
    obtain ⟨U,hU,hu⟩ := ih
    have h1 : Measurable (fun P : Proj E => P (f i)) := eval_meas measurable_id measurable_const
    refine ⟨fun P => if P (f i)=0 then U P else P (f i),
      hU.ite (h1 (measurableSet_singleton 0)) h1,fun P h => ?_⟩
    dsimp only
    by_cases h0 : P (f i)=0
    · rw [ite_eq_left h0]
      obtain ⟨j,hj,hj'⟩ := h
      obtain ⟨l,hl,hl'⟩ := hu P ⟨j,(Finset.mem_insert.mp hj).resolve_left
        (by rintro rfl;exact hj' h0),hj'⟩
      exact ⟨l,Finset.mem_insert_of_mem hl,hl'⟩
    exact ⟨i,Finset.mem_insert_self _ _,h0,ite_eq_right h0⟩

lemma selector_exists (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ f : Proj E → E, Measurable f ∧ ∀ K : Submodule ℝ E, 0<finrank ℝ K →
      f K.starProjection ∈ K ∧ ‖f K.starProjection‖=1 := by
  let U := stdOrthonormalBasis ℝ E
  obtain ⟨b,hm,hb⟩ := finite_select U Finset.univ
  refine ⟨fun P => ray (b P),ray_meas.comp hm,fun K hk => ?_⟩
  obtain ⟨x,hx,hx'⟩ := exists_mem_ne_zero_of_ne_bot
    (show K≠⊥ from mt Submodule.finrank_eq_zero.mpr hk.ne')
  have he : ∃ i ∈ Finset.univ,K.starProjection (U i)≠0 := by
    by_contra! h
    have h0 := starProjection_eq_self_iff.mpr hx
    have hh := U.sum_repr x
    have h1 := congrArg K.starProjection hh
    simp only [map_sum,map_smul,fun i => h i (Finset.mem_univ _),smul_zero,
      Finset.sum_const_zero,h0] at h1
    exact hx' h1.symm
  obtain ⟨i,_,hp,hi⟩ := hb _ he
  dsimp only
  rw [hi]
  exact ⟨K.smul_mem _ (K.starProjection_apply_mem _),ray_unit hp⟩

def pick : Proj E → E := Classical.choose (selector_exists E)

lemma pick_meas : Measurable (pick (E:=E)) := (Classical.choose_spec (selector_exists E)).1

lemma pick_ok (hk : 0<finrank ℝ K) :
    pick K.starProjection ∈ K ∧ ‖pick K.starProjection‖=1 :=
  (Classical.choose_spec (selector_exists E)).2 _ hk

lemma extra_axis (hu : u ∈ K) (hu' : ‖u‖=1) (hd : 2≤finrank ℝ K) :
    pick (dropAxis K.starProjection u) ∈ K ∧
    ⟪pick (dropAxis K.starProjection u),u⟫=0 ∧ ‖pick (dropAxis K.starProjection u)‖=1 := by
  rw [drop_eq hu hu']
  have h := trim_rank hu (by intro h;rw [h,norm_zero] at hu';norm_num at hu')
  exact and_assoc.mp ((and_congr_left' mem_trim).mp (pick_ok (K:=trim K u) (by omega)))

end PL01.Family.Relative.OneQuery.Haar.Many
