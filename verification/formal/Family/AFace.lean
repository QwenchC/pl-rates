import Family.IPQuarter
/-! Contact normals for a finite number of linear walls. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp
namespace Arcs
open Module Submodule
variable {ι : Type*} [Fintype ι] {g : ι → E} {I J : Finset ι}
variable {a b c d r s t z : ℝ} {x y q : E} {U : ℝ → E} {Z : ℝ → ℝ}


section Normals
omit [CompleteSpace E] [Fintype ι]

def space (g : ι → E) (I : Finset ι) := span ℝ (g '' (I:Set ι))

def Hit (g : ι → E) (I : Finset ι) (x : E) (t : ℝ) :=
  ∀ i ∈ I, ⟪g i,x⟫=t

def normal (g : ι → E) (I : Finset ι) : E := by
  classical
  exact if h : ∃ q ∈ space g I, Hit g I q 1 then h.choose else 0

lemma normal_mem (g : ι → E) (I : Finset ι) : normal g I ∈ space g I := by
  unfold normal
  split
  · exact Exists.choose_spec ‹∃ q ∈ space g I, Hit g I q 1› |>.1
  exact zero_mem _

lemma Hit.restrict (h : Hit g I x t) (hi : J ⊆ I) : Hit g J x t :=
  fun i he => h i (hi he)

lemma Hit.normalized (h : Hit g I x t) (ht : 0 < t) : Hit g I (normal g I) 1 := by
  let K := space g I
  have he : ∃ q ∈ space g I, Hit g I q 1 := by
    have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ
      (I.finite_toSet.image g)
    let v := t⁻¹ • x
    refine ⟨K.starProjection v,K.starProjection_apply_mem v,?_⟩
    intro i hi
    have hgi : g i ∈ K := subset_span (Set.mem_image_of_mem g hi)
    have e := K.starProjection_inner_eq_zero v (g i) hgi
    rw [real_inner_comm,inner_sub_right] at e
    rw [←sub_eq_zero.mp e,show v=t⁻¹ • x from rfl,real_inner_smul_right,h i hi,inv_mul_cancel₀ ht.ne']
  unfold normal
  rw [dite_eq_left he]
  exact he.choose_spec.2



lemma Hit.inner (h : Hit g I x t) (hq : Hit g I q 1) (hy : y ∈ space g I) :
    ⟪y,x⟫=t*⟪y,q⟫ := by
  unfold space at hy
  induction hy using span_induction with
  | mem y hmem =>
    obtain ⟨i,hi,rfl⟩ := hmem
    rw [h i hi,hq i hi,mul_one]
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left,inner_add_left,hx,hy,mul_add]
  | smul a y _ e => rw [real_inner_smul_left,real_inner_smul_left,e];ring

lemma Hit.compare (h : Hit g I x t) (hq : Hit g I q 1) (hu : q ∈ space g I) :
    t*‖q‖^2 ≤ ‖q‖*‖x‖ := by
  have e := real_inner_le_norm q x
  rwa [h.inner hq hu,real_inner_self_eq_norm_sq] at e

lemma Hit.extend (h : Hit g I x t) (ht : 0 < t) (hi : J ⊆ I) :
    ‖normal g J‖ ≤ ‖normal g I‖ := by
  have e := ((h.normalized ht).restrict hi).compare ((h.restrict hi).normalized ht)
    (normal_mem g J)
  nlinarith only [e,norm_nonneg (normal g J),norm_nonneg (normal g I)]

lemma Hit.difference (h : Hit g I x t) (h' : Hit g I y s) (hq : Hit g I q 1)
    (hu : q ∈ space g I) (hy : y-x ∈ space g I) :
    y-x=(s-t) • q := by
  let D := (y-x)-(s-t) • q
  have hd : D ∈ space g I := (space g I).sub_mem hy ((space g I).smul_mem _ hu)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  change ⟪D,(y-x)-(s-t) • q⟫=0
  rw [inner_sub_right,inner_sub_right,real_inner_smul_right,h.inner hq hd,h'.inner hq hd]
  ring

lemma Hit.forced (h : Hit g I x t) (h' : Hit g I y s) (hq : Hit g I q 1)
    (hu : q ∈ space g I) (hle : t ≤ s) (hy : ‖y-x‖ ≤ (s-t)*‖q‖) :
    y-x=(s-t) • q := by
  have e := pow_le_pow_left₀ (norm_nonneg _) hy 2
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hk : ‖(y-x)-(s-t) • q‖^2 ≤ 0 := by
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm q (y-x),
      inner_sub_right,h.inner hq hu,h'.inner hq hu,real_inner_self_eq_norm_sq,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith only [e]
  nlinarith only [hk]

end Normals
