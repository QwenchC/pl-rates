import Papers.OneGains
/-! Uniform spherical coordinate, power moments by differentiating rotations. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Sphere
variable {x y a b : E} {d n k m : ℕ} {e t u z : ℝ}

open Submodule

def axis (a x : E) (T : Rot E) := ⟪a,act T x⟫
lemma axis_cont (a x : E) : Continuous (axis a x) := continuous_const.inner (cont_orbit x)

lemma axis_mem (ha : ‖a‖=1) (hx : ‖x‖=1) (T : Rot E) :
    axis a x T ∈ Icc (-1:ℝ) 1 := by
  apply abs_le.mp
  apply (abs_real_inner_le_norm a (act T x)).trans
  simp [ha,hx]

def moment (a x : E) (n : ℕ) := ∫ T, axis a x T ^ n ∂avg E

lemma odd_base (a x : E) : moment a x 1=0 := by
  let S := pack (LinearIsometryEquiv.neg ℝ (E:=E))
  have hs (z : E) : act S z = -z := by rw [show S = _ from rfl,act_pack];rfl
  have h := integral_mul_left_eq_self (μ:=avg E) (axis a x) S
  simp only [axis,act_mul,hs,inner_neg_right,integral_neg] at h
  simp only [moment,axis,pow_one]
  linarith only [h]

def rotTerm (a b z : E) (n : ℕ) :=
  ⟪a,z⟫^(n+2)-((n:ℝ)+1)*⟪b,z⟫^2*⟪a,z⟫^n

lemma vanish (H : Axes a b) (x : E) (n : ℕ) :
    ∫ T, rotTerm a b (act T x) n ∂avg E = 0 := by
  apply spin_mean H x (g:=fun z => rotTerm a b z n) (f:=fun z => ⟪b,z⟫*⟪a,z⟫^(n+1)) (by fun_prop)
    (by unfold rotTerm;fun_prop)
  intro t z
  simp only [rotTerm,H.first,H.second]
  convert (right_rate t a b z).mul ((left_rate t a b z).pow (n+1)) using 1
  all_goals try rfl
  simp only [Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  ring

lemma aligned_basis (ha : ‖a‖=1) (hd : finrank ℝ E = d) (i : Fin d) :
    ∃ B : OrthonormalBasis (Fin d) ℝ E, B i=a := by
  let B := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
  let L := (ℝ ∙ (B i-a))ᗮ.reflection
  exact ⟨B.map L,reflection_sub ((B.orthonormal.1 i).trans ha.symm)⟩

omit [FiniteDimensional ℝ E] in
lemma sum_sq (B : OrthonormalBasis (Fin d) ℝ E) (y : E) :
    ∑ j, ⟪B j,y⟫^2=‖y‖^2 := by
  simp_rw [sq]
  rw [← real_inner_self_eq_norm_mul_norm,← B.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (B j) y]

end Sphere

end PL01.Family.Relative.OneQuery.Haar
