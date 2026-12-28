import Papers.Layer
/-! Paper III. The weighted speed inequality by scalar absolutely continuous projections.
No differentiability of a Hilbert-valued path is needed for the upper bound. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace TwoQuery.Dual
open Interp MeasureTheory
variable {a b t : ℝ}

variable {ι : Type*} [Fintype ι] {R : ℝ} {X : ℝ → E}
variable {d : ι → Site E}

def Speed (R : ℝ) (X : ℝ → E) : Prop := 0 ≤ R ∧
    ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, ‖X u-X v‖ ≤ |u-v| * R

def plane (s : Site E) (X : ℝ → E) (u : ℝ) := s.test 0 (X u)

omit [CompleteSpace E] in
lemma plane_sub (s : Site E) (X : ℝ → E) (u v : ℝ) :
    plane s X u-plane s X v = ⟪s.g, X u-X v⟫ := by
  simp [plane,Site.test,inner_sub_right]

omit [CompleteSpace E] in
lemma Speed.ac (H : Speed R X) (s : Site E) : AbsolutelyContinuousOnInterval (plane s X) 0 1 := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨‖s.g‖ * R,mul_nonneg (norm_nonneg _) H.1⟩)
  rw [uIcc_of_le zero_le_one]
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [Real.dist_eq,Real.dist_eq,plane_sub]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (H.2 u hu v hv) (norm_nonneg _)).trans_eq (by change ‖s.g‖ * (|u-v| * R)=‖s.g‖ * R * |u-v|;ring))

def combine (d : ι → Site E) (c : ι → ℝ) := ∑ j, c j • (d j).g

omit [CompleteSpace E] in
lemma Speed.at_point (H : Speed R X) (ht : t ∈ Ioo (0:ℝ) 1)
    (hd : ∀ j, DifferentiableAt ℝ (plane (d j) X) t) (c : ι → ℝ) :
    ∑ j, c j * deriv (plane (d j) X) t ≤ ‖combine d c‖ * R := by
  let f := ∑ j, (fun u => c j * plane (d j) X u)
  have hf : HasDerivAt f (∑ j, c j * deriv (plane (d j) X) t) t :=
    HasDerivAt.sum fun j _ => (hd j).hasDerivAt.const_mul (c j)
  rw [← hf.deriv]
  apply le_trans (Real.le_norm_self _)
  apply norm_deriv_le_of_lip' (mul_nonneg (norm_nonneg _) H.1)
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  have he : f u - f t = ⟪combine d c,X u-X t⟫ := by
    simp only [f,Finset.sum_apply,← Finset.sum_sub_distrib,← mul_sub,
      plane_sub,combine,sum_inner,real_inner_smul_left]
  rw [he,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (H.2 u hu t (Ioo_subset_Icc_self ht)) (norm_nonneg _)).trans_eq
      (by ring))

omit [CompleteSpace E] in
lemma Speed.linear (H : Speed R X) (d : ι → Site E) (w : ι → ℝ → ℝ) :
    ∀ᵐ t ∂timeMeasure, ∑ j, w j t * deriv (plane (d j) X) t ≤ ‖combine d (fun j => w j t)‖ * R := by
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  have hd : ∀ᵐ t, ∀ j, t ∈ uIcc (0:ℝ) 1 → DifferentiableAt ℝ (plane (d j) X) t :=
    ae_all_iff.mpr fun _ => (H.ac _).ae_differentiableAt
  have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by
    rw [ae_iff];simp
  filter_upwards [hd,h1] with t ht hne
  intro h
  have h' : t ∈ Ioo (0:ℝ) 1 := ⟨h.1,lt_of_le_of_ne h.2 hne⟩
  exact H.at_point h' (fun j => ht j (by rw [uIcc_of_le zero_le_one];exact Ioo_subset_Icc_self h'))
    (fun j => w j t)

lemma young {x z E₀ : ℝ} (ha : 0<a) (hb : 0<b) (hr : a*R^2/2=E₀)
    (h : z ≤ x*R) : z ≤ b*E₀+x^2/(2*a*b) := by
  subst E₀
  apply h.trans
  field_simp
  linarith only [sq_nonneg (x-a*b*R)]

end TwoQuery.Dual
end PL01.Family
