import Papers.BestCall
/-! Paper V. A random coordinate and a *positive* query displacement.
The reading can be chosen adversarially for each sampled direction. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative.OneQuery
open Module
variable {p ℓ e h α R r τ m b t : ℝ} {F : Smooth E} {x y g v u w z : E}

variable {d : ℕ} {U : OrthonormalBasis (Fin d) ℝ E} {W : Fin d → E}


def cost (p ℓ h e τ : ℝ) := √(2*factorSq p ℓ h e)*(h*((3/2+e)*τ)) +
  (h*((3/2+e)*τ))^2/2
def output (h τ : ℝ) (u : E) (f : ℝ) (v : E) :=
  -(h • estimate τ u f v)

lemma perturb (H : Valid p ℓ) (hh : 0<h) (he : 0 ≤ e)
    (A : Admissible F p ℓ) (hf : F.f 0=1)
    (hw : ‖w‖ ≤ e*‖F.g 0‖) (hz : ‖z-(F.g 0+w)‖ ≤ (3/2+e)*τ) :
    F.f (-(h • z)) ≤ F.f (ideal h (F.g 0) w)+cost p ℓ h e τ := by
  let y := ideal h (F.g 0) w
  let x := -(h • z)
  let b := h*((3/2+e)*τ)
  have h1 : F.f y ≤ factorSq p ℓ h e := by
    have ha : Instance F p ℓ e 0 1 (F.g 0+w) :=
      ⟨A,hf,hf,by simpa only [add_sub_cancel_left] using hw⟩
    simpa [y,ideal] using upper H he h ha
  have h2 : ‖F.g y‖ ≤ √(2*factorSq p ℓ h e) :=
    Real.le_sqrt_of_sq_le ((F.descent A.nn _).trans
      (mul_le_mul_of_nonneg_left h1 zero_le_two))
  have h3 : ‖x-y‖ ≤ b := by
    rw [show x-y= -(h • (z-(F.g 0+w))) by unfold x y ideal;module,
      norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left hz hh.le
  have h4 := (abs_le.mp (F.quadratic y (x-y))).2
  rw [add_sub_cancel] at h4
  have h5 := (le_abs_self _).trans ((abs_real_inner_le_norm (F.g y) (x-y)).trans
    (mul_le_mul h2 h3 (norm_nonneg _) (sqrt_nonneg _)))
  change F.f x ≤ F.f y + (√(2*factorSq p ℓ h e)*b+b^2/2)
  linarith only [h4,h5,pow_le_pow_left₀ (norm_nonneg _) h3 2]

theorem coordinate (H : Valid p ℓ) (hh : 1<h) (he : 0<e)
    (hd : 0<d) (U : OrthonormalBasis (Fin d) ℝ E) (ht : 0<τ)
    (A : Admissible F p ℓ) (hf : F.f 0=1)
    (V : Fin d → E) (hv : ∀ i, ‖V i-F.g (τ • U i)‖ ≤ e*‖F.g (τ • U i)‖) :
    (∑ i,F.f (output h τ (U i) (F.f (τ • U i)) (V i)))/(d:ℝ) ≤
      factorSq p ℓ h e - bonus p ℓ h e/(d:ℝ)+cost p ℓ h e τ := by
  choose W ho hw hz using fun i => secant (U.norm_eq_one i) ht he.le hf (hv i)
  have h1 := loss_charge H hh he A hf hd ho hw
  have h2 := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    perturb H (zero_lt_one.trans hh) he.le A hf (hw i) (hz i))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h2
  rw [div_le_iff₀ (by positivity),add_mul,sub_mul,div_mul_cancel₀ _ (by positivity)]
  unfold output
  linarith only [h1,h2]

end Relative.OneQuery
end PL01.Family
