import Papers.Compress
/-! Paper II. Uniform bounds and compactness of sites and all path coordinates. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Interp.Table
variable {n k : ℕ} {a m t : ℝ} {q : ℕ → ℝ}
variable {A : Fin (n+1) → Fin (n+1) → ℝ} {d : Fin (n+1) → Site E}
variable {Y : Fin (n+1) → ℕ → E} {X : Fin (n+1) → ℝ → E}


open Metric

def cloud : Ultrafilter ℕ := Ultrafilter.of atTop
abbrev along : Filter ℕ := cloud.toFilter

lemma limit_in_ball {V : Type*} [NormedAddCommGroup V] [ProperSpace V] (f : ℕ → V)
    (R : ℝ) (hf : ∀ j, ‖f j‖ ≤ R) : ∃ z, Tendsto f along (𝓝 z) := by
  have hu : (↑(Ultrafilter.map f cloud) : Filter V) ≤ 𝓟 (closedBall (0:V) R) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact mem_map.mpr (Eventually.of_forall fun j => by
      simpa only [mem_closedBall,dist_zero_right] using hf j)
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ hu
  exact ⟨z,hz⟩

def roomBound (a r : ℝ) := √(2*r^2/a) + (r+r)

omit [CompleteSpace E] in
lemma compact_caps (ha : 0<a) (hm : m≤0) (H : Matches A d)
    (hx : (d 0).x=0) (hv : (d 0).val=1) (W : Walks a m d X) (i : Fin (n+1)) :
    ‖(d i).x‖ ≤ scale A i ∧ ‖(d i).g‖ ≤ scale A i ∧ ‖(d i).val‖ ≤ 2*(scale A i)^2 ∧
    ∀ u ∈ Icc (0:ℝ) 1, ‖X i u‖ ≤ roomBound a (scale A i) := by
  have h := bounds hm (mesh (k:=1) one_pos) (W.grid (mesh (k:=1) one_pos)) H hv
  have hb : ‖(d i).x‖ ≤ scale A i := by
    rw [H i,hx,zero_sub,norm_neg,scale_eq]
    apply (norm_sum_le _ _).trans
    apply le_add_of_nonneg_of_le (by norm_num : (0:ℝ)≤2)
    exact Finset.sum_le_sum fun j _ => by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h j).1 (abs_nonneg _)
  obtain ⟨hg,hr⟩ := h i
  refine ⟨hb,hg,?_,?_⟩
  · have nn := W.nn i
    unfold Site.rest at nn hr
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith only [nn,sq_nonneg ‖(d i).g‖])]
    linarith only [hr,pow_le_pow_left₀ (norm_nonneg _) hg 2,sq_nonneg (scale A i)]
  · intro u hu
    have hs := W.travel i u hu 1 (right_mem_Icc.mpr zero_le_one)
    rw [W.tip,abs_of_nonpos (sub_nonpos.mpr hu.2)] at hs
    have hy : ‖(d i).y‖ ≤ scale A i + scale A i := (norm_sub_le _ _).trans (add_le_add hb hg)
    have ht : (d i).radius a ≤ √(2*(scale A i)^2/a) :=
      sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num)) ha.le)
    have hn := mul_le_of_le_one_left ((d i).radius_nn a) (show -(u-1) ≤ 1 by linarith only [hu.1])
    exact (norm_le_norm_sub_add (X i u) (d i).y).trans (add_le_add (hs.trans (hn.trans ht)) hy)

structure Settles (f : ℕ → Fin (n+1) → Site E) (Y : ℕ → Fin (n+1) → ℝ → E)
    (d : Fin (n+1) → Site E) (X : Fin (n+1) → ℝ → E) : Prop where
  px : ∀ i, Tendsto (fun j => (f j i).x) along (𝓝 (d i).x)
  pg : ∀ i, Tendsto (fun j => (f j i).g) along (𝓝 (d i).g)
  pv : ∀ i, Tendsto (fun j => (f j i).val) along (𝓝 (d i).val)
  pw : ∀ i, ∀ u ∈ Icc (0:ℝ) 1, Tendsto (fun j => Y j i u) along (𝓝 (X i u))

variable {f : ℕ → Fin (n+1) → Site E} {Z : ℕ → Fin (n+1) → ℝ → E}

omit [CompleteSpace E] in
lemma take_limits [ProperSpace E] (ha : 0<a) (hm : m≤0) (H : ∀ j, Matches A (f j))
    (hx : ∀ j, (f j 0).x=0) (hv : ∀ j, (f j 0).val=1) (W : ∀ j, Walks a m (f j) (Z j)) :
    ∃ d X, Settles f Z d X := by
  have h (j i) := compact_caps ha hm (H j) (hx j) (hv j) (W j) i
  choose x hX using fun i => limit_in_ball (fun j => (f j i).x) _ (fun j => (h j i).1)
  choose g hG using fun i => limit_in_ball (fun j => (f j i).g) _ (fun j => (h j i).2.1)
  choose v hV using fun i => limit_in_ball (fun j => (f j i).val) _ (fun j => (h j i).2.2.1)
  choose p hP using fun i (u : Icc (0:ℝ) 1) =>
    limit_in_ball (fun j => Z j i u.val) _ (fun j => (h j i).2.2.2 _ u.property)
  refine ⟨fun i => ⟨x i,v i,g i⟩,fun i u => if hu : u ∈ Icc (0:ℝ) 1 then p i ⟨u,hu⟩ else 0,
    hX,hG,hV,?_⟩
  intro i u hu
  rw [dite_eq_left hu]
  exact hP i ⟨u,hu⟩

end Interp.Table
end PL01.Family
