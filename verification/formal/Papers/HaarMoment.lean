import Papers.ProjectionRate
/-! Paper V. Uniform bound on the inverse projection moments. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {a b x y : E} {θ t ε : ℝ} {m n : ℕ}

variable {B : Fin n → E}


def frac (B : Fin n → E) (a : E) (ε : ℝ) (x : E) :=
  ⟪a,x⟫^2/(mass B x+ε)

omit [FiniteDimensional ℝ E] in
lemma frac_cont (B : Fin n → E) (a : E) (hε : 0<ε) : Continuous (frac B a ε) := by
  unfold frac
  exact (by fun_prop : Continuous (fun x => ⟪a,x⟫^2)).div
    ((continuous_mass B).add continuous_const) (fun x => (mass_pos B x hε).ne')

omit [FiniteDimensional ℝ E] in
lemma summed (B : Fin n → E) (a x : E) (hε : 0<ε) :
    ((n:ℝ)-2)*frac B a ε x ≤ 1+∑ i,diff B a i ε x := by
  have hh : (∑ i,diff B a i ε x) = ((n:ℝ)*⟪a,x⟫^2-mass B x)/(mass B x+ε)-
      2*⟪a,x⟫^2*mass B x/(mass B x+ε)^2 := by
    simp only [diff,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mass]
  have hp := mass_pos B x hε
  rw [hh,frac]
  field_simp
  linarith only [mul_nonneg hε.le hp.le,mul_nonneg hε.le (sq_nonneg ⟪a,x⟫)]

theorem Normal.regularized (H : Normal a B) (hn : 2<n) (x : E) (hε : 0<ε) :
    ∫ T, frac B a ε (act T x) ∂avg E ≤ 1/((n:ℝ)-2) := by
  have h1 : (2:ℝ)<n := by exact_mod_cast hn
  have h2 : Integrable (fun T => ((n:ℝ)-2)*frac B a ε (act T x)) (avg E) :=
    (average_int ((frac_cont B a hε).comp (cont_orbit x))).const_mul _
  have h3 (i : Fin n) : Integrable (fun T => diff B a i ε (act T x)) (avg E) :=
    average_int ((continuous_diff _ _ _ hε).comp (cont_orbit x))
  have h4 := integrable_finsetSum Finset.univ (fun i _ => h3 i)
  have hs := integral_mono h2 ((integrable_const (1:ℝ)).add h4) (fun T => summed B a (act T x) hε)
  simp only [Pi.add_apply] at hs
  rw [integral_const_mul,integral_add (integrable_const _) h4,integral_finsetSum _ (fun i _ => h3 i),
    integral_const,probReal_univ,one_smul] at hs
  simp only [fun i => H.zero_mean i hε x,Finset.sum_const_zero,add_zero] at hs
  rw [le_div_iff₀ (sub_pos.mpr h1),mul_comm]
  exact hs

end PL01.Family.Relative.OneQuery.Haar
