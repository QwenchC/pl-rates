import Papers.HaarZero
/-! Paper V. Differentiating a regularized projection ratio in each coordinate plane. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {a b x y : E} {θ t ε : ℝ} {m n : ℕ}

variable {B : Fin n → E}


def mass (B : Fin n → E) (x : E) := ∑ j,⟪B j,x⟫^2

def obj (B : Fin n → E) (a : E) (i : Fin n) (ε : ℝ) (x : E) :=
  ⟪a,x⟫*⟪B i,x⟫/(mass B x+ε)

def diff (B : Fin n → E) (a : E) (i : Fin n) (ε : ℝ) (x : E) :=
  (⟪a,x⟫^2-⟪B i,x⟫^2)/(mass B x+ε)-
    2*⟪a,x⟫^2*⟪B i,x⟫^2/(mass B x+ε)^2

structure Normal (a : E) (B : Fin n → E) : Prop where
  ortho : Orthonormal ℝ B
  axes : ∀ i, Axes a (B i)

omit [FiniteDimensional ℝ E] in
lemma mass_nn (B : Fin n → E) (x : E) : 0 ≤ mass B x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

omit [FiniteDimensional ℝ E] in
lemma continuous_mass (B : Fin n → E) : Continuous (mass B) := by unfold mass;fun_prop

omit [FiniteDimensional ℝ E] in
lemma mass_pos (B : Fin n → E) (x : E) (hε : 0<ε) : 0 < mass B x+ε :=
  add_pos_of_nonneg_of_pos (mass_nn B x) hε

omit [FiniteDimensional ℝ E] in
lemma continuous_diff (B : Fin n → E) (a : E) (i : Fin n) (hε : 0<ε) :
    Continuous (diff B a i ε) := by
  unfold diff
  exact (Continuous.div (by fun_prop) ((continuous_mass B).add continuous_const)
    (fun x => (mass_pos B x hε).ne')).sub (Continuous.div (by fun_prop)
      (((continuous_mass B).add continuous_const).pow 2) (fun x => pow_ne_zero _ (mass_pos B x hε).ne'))

namespace Normal
variable (H : Normal a B)
include H

omit [FiniteDimensional ℝ E] in
lemma swept (i : Fin n) (x : E) (t : ℝ) :
    mass B (spin t a (B i) x) = mass B x-⟪B i,x⟫^2+(right t a (B i) x)^2 := by
  unfold mass
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => ⟪B j,x⟫^2) (Finset.mem_univ i),
    add_sub_cancel_right,(H.axes i).second]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have ho := H.ortho.2 (Finset.mem_erase.mp hj).1
  rw [spin,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm a (B j),(H.axes j).zero,ho]
  ring

omit [FiniteDimensional ℝ E] in
lemma objective_rate (i : Fin n) (hε : 0<ε) (t : ℝ) (x : E) :
    HasDerivAt (fun θ => obj B a i ε (spin θ a (B i) x))
      (diff B a i ε (spin t a (B i) x)) t := by
  have h := mass_pos B (spin t a (B i) x) hε
  rw [H.swept] at h
  have dl := left_rate t a (B i) x
  have dr := right_rate t a (B i) x
  have he := (dl.mul dr).div (((dr.pow 2).const_add (mass B x-⟪B i,x⟫^2)).add_const ε) h.ne'
  simp only [obj,diff,(H.axes i).first,(H.axes i).second,H.swept]
  convert he using 1
  all_goals try rfl
  simp only [Pi.mul_apply,Pi.pow_apply]
  field_simp;ring

lemma zero_mean (i : Fin n) (hε : 0<ε) (x : E) :
    ∫ T, diff B a i ε (act T x) ∂avg E = 0 := by
  refine spin_mean (H.axes i) x (f:=obj B a i ε) ?_ ?_ (H.objective_rate i hε)
  · exact Continuous.div (by fun_prop) ((continuous_mass B).add continuous_const)
      (fun x => (mass_pos B x hε).ne')
  exact (Continuous.div (by fun_prop) ((continuous_mass B).add continuous_const)
    (fun x => (mass_pos B x hε).ne')).sub (Continuous.div (by fun_prop)
      (((continuous_mass B).add continuous_const).pow 2) (fun x => pow_ne_zero _ (mass_pos B x hε).ne'))

end Normal

end PL01.Family.Relative.OneQuery.Haar
