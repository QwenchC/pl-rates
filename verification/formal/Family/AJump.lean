import Family.ASecant
/-! Strict monotonicity excludes all jumps and identifies moving walls. -/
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

omit [CompleteSpace E]
open scoped Classical
variable {S : Finset ℝ} {w : ℝ → ℝ} {B : ℝ → ι → ℝ}
variable {T : Set ℝ} {D : ℝ → E} {H : ι → ℝ} {ε : ℝ}


namespace Net
variable (h : Net g H b (Icc 0 b) B D)
include h

lemma no_jump (ht : t ∈ Ioo 0 b) : prior B t=after B t := by
  let X := prior B t
  let Y := after B t
  let u := unit (center g X)
  let v := unit (center g Y)
  have hl : X ≤ Y := h.inc _
  have hs (i : ι) (hi : X i < Y i) : t ≤ ⟪g i,u⟫ ∧ ⟪g i,v⟫ ≤ t :=
    ⟨h.pre ht i (h.contact ht i hi),h.post ht i (h.contact ht i hi)⟩
  have aux (z : E) : ⟪center g Y-center g X,z⟫ = ∑ i,(Y i-X i)*⟪g i,z⟫ := by
    rw [center,center,←Finset.sum_sub_distrib,sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [←sub_smul,real_inner_smul_left]
  have he : center g Y=center g X := by
    apply unit_strict
    change ⟪center g Y-center g X,v-u⟫ ≤ 0
    rw [aux]
    apply Finset.sum_nonpos
    intro i _
    rcases (hl i).eq_or_lt with hi|hi
    · rw [hi,sub_self,zero_mul]
    rw [inner_sub_right]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.le)
      (sub_nonpos.mpr ((hs i hi).2.trans (hs i hi).1))
  have e := aux u
  rw [he,sub_self,inner_zero_left] at e
  have nn (i : ι) : 0 ≤ (Y i-X i)*⟪g i,u⟫ := by
    rcases (hl i).eq_or_lt with hi|hi
    · simp [hi]
    exact (mul_pos (sub_pos.mpr hi) (ht.1.trans_le (hs i hi).1)).le
  funext i
  apply (hl i).eq_or_lt.resolve_right
  intro hi
  have hp := mul_pos (sub_pos.mpr hi) (ht.1.trans_le (hs i hi).1)
  exact not_le.mpr hp ((Finset.single_le_sum (fun i _ => nn i)
    (Finset.mem_univ i)).trans e.ge)

lemma continuous (ht : t ∈ Ioo 0 b) : ContinuousAt B t :=
  continuousAt_pi.mpr fun i =>
    (h.row_up i).continuousAt_iff_leftLim_eq_rightLim.mpr (congrFun (h.no_jump ht) i)

lemma equal (ht : t ∈ Ioo 0 b) (i : ι) (hc : t^2/2+⟪g i,D t⟫=H i) :
    ⟪g i,unit (center g (B t))⟫=t := by
  have e : prior B t=B t := tendsto_nhds_unique (h.left t)
    ((h.continuous ht).tendsto.mono_left nhdsWithin_le_nhds)
  have e' : after B t=B t := (h.no_jump ht).symm.trans e
  have h1 := h.pre ht i hc
  have h2 := h.post ht i hc
  rw [e] at h1
  rw [e'] at h2
  exact h2.antisymm h1

lemma inactive (ht : t ∈ Ioo 0 b) (i : ι)
    (he : ⟪g i,center g (B t)⟫ ≠ t*scale (center g (B t))) :
    ∀ᶠ r in 𝓝 t,B r i=B t i := by
  apply h.flat ht i
  apply lt_of_le_of_ne (h.wall _ (Ioo_subset_Icc_self ht) i)
  intro eq
  have e := h.equal ht i eq.symm
  rw [unit,real_inner_smul_right,←div_eq_inv_mul,div_eq_iff (scale_pos _).ne'] at e
  exact he e
end Net
