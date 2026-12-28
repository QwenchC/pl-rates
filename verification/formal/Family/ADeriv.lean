import Family.ARise
/-! Classical velocity at every interior time. -/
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



lemma derivative (ht : t ∈ Ioo 0 b) :
    HasDerivAt D (-unit (vector g B t)) t := by
  rw [hasDerivAt_iff_isLittleO,isLittleO_iff]
  intro ε he
  have eu := (small_left g (h.continuous ht).tendsto).eventually_lt tendsto_const_nhds he
  have ev := (small_right g (h.continuous ht).tendsto).eventually_lt tendsto_const_nhds he
  filter_upwards [eu,ev,Icc_mem_nhds ht.1 ht.2] with s hs ht' hr
  have hi := Ioo_subset_Icc_self ht
  rw [Real.norm_eq_abs,vector]
  rcases le_total s t with hst|hst
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst),smul_neg,←neg_smul,neg_sub]
    exact (h.secant _ hr _ hi hst _ (right_mem_Icc.mpr hst)).trans (by
      rw [mul_comm ε];exact mul_le_mul_of_nonneg_left hs.le (sub_nonneg.mpr hst))
  rw [abs_of_nonneg (sub_nonneg.mpr hst),←norm_neg,smul_neg,sub_neg_eq_add,neg_add,neg_sub,←sub_eq_add_neg]
  exact (h.secant _ hi _ hr hst _ (left_mem_Icc.mpr hst)).trans (by
    rw [mul_comm ε];exact mul_le_mul_of_nonneg_left ht'.le (sub_nonneg.mpr hst))

end Net

def spanArea (k t : ℝ) : ℝ :=
  if k=0 then t else PairTest.primitive 0 1 (k*t)/k
def track (q A : E) (t : ℝ) : E := (t^2/2) • q + spanArea ‖q‖ t • A
def speed (q A : E) (t : ℝ) : E := t • q + PairTest.ordinate (‖q‖*t) • A

lemma span_cont (k : ℝ) : Continuous (spanArea k) := by
  unfold spanArea
  by_cases e : k=0
  · simp only [e];exact continuous_id
  simp only [ite_eq_right e]
  unfold PairTest.primitive PairTest.ordinate
  fun_prop

lemma span_deriv {k : ℝ} (hk : 0 ≤ k) (ht : 0 < t) (he : k*t < 1) :
    HasDerivAt (spanArea k) (PairTest.ordinate (k*t)) t := by
  rcases hk.eq_or_lt with rfl|hl
  · unfold spanArea;simpa [PairTest.ordinate] using (hasDerivAt_id' t)
  have h₁ : HasDerivAt (fun t => k*t) k t := by simpa using (hasDerivAt_id' t).const_mul k
  have h₂ := ((PairTest.prim_deriv 0 1 (mul_pos hl ht) he).comp t h₁).div_const k
  unfold spanArea
  simp only [ite_eq_right hl.ne']
  simpa only [Function.comp_def,PairTest.curve,zero_mul,one_mul,zero_add,mul_div_cancel_right₀ _ hl.ne'] using h₂

lemma track_cont : Continuous (fun p : E × ℝ => track q p.1 p.2) := by
  have h := span_cont ‖q‖
  unfold track
  fun_prop

lemma track_fixed (q x : E) : Continuous (track q x) :=
  track_cont.comp (continuous_const.prodMk continuous_id)

lemma track_deriv (q x : E) (ht : 0 < t) (he : ‖q‖*t < 1) :
    HasDerivAt (track q x) (speed q x t) t := by
  have e : HasDerivAt (fun t : ℝ => t^2/2) t t := by
    convert! ((hasDerivAt_id' t).pow 2).div_const 2 using 1;ring
  exact (e.smul_const q).add
    ((span_deriv (norm_nonneg q) ht he).smul_const x)
