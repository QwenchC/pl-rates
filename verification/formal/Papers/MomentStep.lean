import Papers.AxisMoment
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Sphere
variable {x y a b : E} {d n k m : ℕ} {e t u z : ℝ}


omit [FiniteDimensional ℝ E] in
lemma sum_term (B : OrthonormalBasis (Fin (k+2)) ℝ E) (i : Fin (k+2)) (hy : ‖y‖=1) (n : ℕ) :
    ∑ j ∈ Finset.univ.erase i,rotTerm (B i) (B j) y n =
    ((k:ℝ)+n+2)*⟪B i,y⟫^(n+2)-((n:ℝ)+1)*⟪B i,y⟫^n := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  simp only [rotTerm,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,sum_sq B y,
    hy,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem moment_next (ha : ‖a‖=1) (hx : ‖x‖=1) (hd : finrank ℝ E = k+2) (n : ℕ) :
    ((k:ℝ)+n+2)*moment a x (n+2)=((n:ℝ)+1)*moment a x n := by
  obtain ⟨B,hB⟩ := aligned_basis ha hd 0
  subst a
  let i : Fin (k+2) := 0
  let s := Finset.univ.erase i
  have hi (j : Fin (k+2)) : Integrable (fun T => rotTerm (B i) (B j) (act T x) n) (avg E) := by
    apply average_int
    have h := cont_orbit x
    unfold rotTerm; fun_prop
  have h1 (j : Fin (k+2)) (hj : j ∈ s) :
      ∫ T, rotTerm (B i) (B j) (act T x) n ∂avg E = 0 := by
    apply vanish
    exact ⟨B.orthonormal.1 _,B.orthonormal.1 _,B.orthonormal.2 (Finset.mem_erase.mp hj).1.symm⟩
  have h2 : (∫ T, ∑ j ∈ s, rotTerm (B i) (B j) (act T x) n ∂avg E)=0 := by
    rw [integral_finsetSum _ (fun j _ => hi j)]
    exact Finset.sum_eq_zero h1
  have he (T : Rot E) : (∑ j ∈ s,rotTerm (B i) (B j) (act T x) n) =
      ((k:ℝ)+n+2)*axis (B i) x T^(n+2)-((n:ℝ)+1)*axis (B i) x T^n :=
    sum_term B i (by rw [LinearIsometryEquiv.norm_map,hx]) _
  have h3 (m : ℕ) : Integrable (fun T => axis (B i) x T^m) (avg E) := average_int ((axis_cont (B i) x).pow m)
  simp_rw [he] at h2
  rw [integral_sub ((h3 (n+2)).const_mul _) ((h3 n).const_mul _),
    integral_const_mul,integral_const_mul] at h2
  exact sub_eq_zero.mp h2

end Sphere

end PL01.Family.Relative.OneQuery.Haar
