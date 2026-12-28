import Papers.PlanarData
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open _root_.PL01.Family.Lift
variable {m n : ℕ} {p ℓ e Q r s h η : ℝ} {D : Smooth Plane} {v U Y : Plane}

def offset (D : Smooth Plane) (v : Plane) := ‖D.g 0‖⁻¹ • (v-D.g 0)

lemma offset_norm (H : Valid p ℓ) (L : Anchor D v Y p ℓ e Q) :
    ‖offset D v‖=e := by
  rw [offset,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (L.speed H)),L.noise]
  field_simp [(L.speed H).ne']

lemma in_plane (H : Valid p ℓ) (L : Anchor D v Y p ℓ e Q) (x : Plane) :
    ‖D.g x+‖D.g x‖ • offset D v-v‖ ≤ (1+e)*‖x‖ := by
  have hz : D.g 0+‖D.g 0‖ • offset D v=v := by
    rw [offset,smul_inv_smul₀ (L.speed H).ne',add_sub_cancel]
  have hg : ‖D.g x-D.g 0‖ ≤ ‖x‖ := by simpa using D.lip x 0
  nth_rw 2 [← hz]
  rw [add_sub_add_comm,← sub_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,offset_norm H L,Real.norm_eq_abs,add_mul,one_mul,mul_comm e]
  exact add_le_add hg (mul_le_mul_of_nonneg_right
    ((abs_norm_sub_norm_le _ _).trans hg) (by rw [← offset_norm H L];exact norm_nonneg _))

namespace Block
variable (K : Block E m n) (D : Smooth Plane) (H : Valid p ℓ) (v : Plane)

def read (x : E) := (K.model D H).g x+K.J (‖D.g (project K.J x)‖ • offset D v)

lemma read_cont : Continuous (K.read D H v) :=
  (K.model D H).cont.add (K.J.continuous.comp
    (((D.cont.comp (project K.J).continuous).norm).smul continuous_const))

lemma read_near (L : Anchor D v Y p ℓ e Q) (x : E) :
    ‖project K.J (K.read D H v x)-v‖ ≤ (1+e)*‖project K.J x‖ := by
  simpa [read,model] using in_plane H L (project K.J x)

lemma answer [MeasurableSpace E] [BorelSpace E] (L : Anchor D v Y p ℓ e Q) :
    reply (K.model D H) (K.read D H v) p ℓ e := by
  refine ⟨K.admissible H D L.ad,by simp [model,L.init],(K.read_cont D H v).measurable,?_⟩
  intro x
  rw [read,add_sub_cancel_left,K.J.norm_map,norm_smul,offset_norm H L,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by rw [← offset_norm H L];exact norm_nonneg _)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [model,K.sum_sq]
  linarith only [sq_nonneg ‖p • project K.A x‖,sq_nonneg ‖K.R x‖]

lemma observable (x : E) (r s : ℝ) (y : Plane) :
    (r+p*s)^2*‖project K.A x‖^2+(r+s)^2*‖project K.B x‖^2 ≤
      ‖r • x+s • K.read D H v x-K.J y‖^2 := by
  apply le_trans _ (K.projAB _)
  have ha : project K.A (K.read D H v x) = p • project K.A x := by simp [read,model]
  have hb : project K.B (K.read D H v x) = project K.B x := by simp [read,model]
  simp only [map_sub,map_add,map_smul,ha,hb,K.projAJ,K.projBJ,sub_zero,
    smul_smul,mul_comm s p,← add_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,le_refl]

end Block

end PL01.Family.Relative.OneQuery.Haar
