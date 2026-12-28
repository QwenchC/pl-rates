import Papers.HaarMoment
/-! Paper V. Monotone limits avoid assigning any finite meaning to a positive
numerator over a zero projection. Only a *bound* on the mean is needed. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {a b x y : E} {θ t ε : ℝ} {m n : ℕ}

variable {B : Fin n → E}

variable {J : Fin 2 → E} {c : ℝ}


def reg (j : ℕ) : ℝ := 1/((j:ℝ)+1)

lemma reg_pos (j : ℕ) : 0<reg j := by unfold reg;positivity
lemma reg_top : Tendsto reg atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
lemma reg_anti : Antitone reg := fun _ _ h => one_div_le_one_div_of_le (by positivity)
  (add_le_add_left (by exact_mod_cast h) _)

def gross (J : Fin 2 → E) (B : Fin n → E) (c ε : ℝ) (x : E) :=
  c*(mass J x/(mass B x+ε))

def leak (J : Fin 2 → E) (B : Fin n → E) (c : ℝ) (x : E) : ℝ≥0∞ :=
  ⨆ j : ℕ, ENNReal.ofReal (gross J B c (reg j) x)

omit [FiniteDimensional ℝ E] in
lemma gross_nn (J : Fin 2 → E) (B : Fin n → E) (hc : 0 ≤ c) (hε : 0<ε) (x : E) :
    0 ≤ gross J B c ε x :=
  mul_nonneg hc (div_nonneg (mass_nn _ _) (mass_pos _ _ hε).le)

omit [FiniteDimensional ℝ E] in
lemma gross_cont (J : Fin 2 → E) (B : Fin n → E) (c : ℝ) (hε : 0<ε) :
    Continuous (gross J B c ε) :=
  continuous_const.mul ((continuous_mass J).div ((continuous_mass B).add continuous_const)
    (fun x => (mass_pos B x hε).ne'))

lemma gross_average (H : ∀ i,Normal (J i) B) (hn : 2<n) (hc : 0 ≤ c) (hε : 0<ε) (x : E) :
    ∫ T,gross J B c ε (act T x) ∂avg E ≤ 2*c/((n:ℝ)-2) := by
  have hg : gross J B c ε = fun x => c*(frac B (J 0) ε x+frac B (J 1) ε x) := by
    ext y
    simp only [gross,mass,Fin.sum_univ_two,frac,add_div]
  have hi (a : E) : Integrable (fun T => frac B a ε (act T x)) (avg E) :=
    average_int ((frac_cont B a hε).comp (cont_orbit _))
  rw [hg,integral_const_mul,integral_add (hi _) (hi _)]
  have h0 := (H 0).regularized hn x hε
  have h1 := (H 1).regularized hn x hε
  rw [div_eq_mul_inv] at h0 h1 ⊢
  linear_combination c*h0+c*h1

lemma leak_meas (J : Fin 2 → E) (B : Fin n → E) (c : ℝ) (x : E) :
    Measurable (fun T : Rot E => leak J B c (act T x)) :=
  Measurable.iSup fun j => (ENNReal.continuous_ofReal.comp
    ((gross_cont J B c (reg_pos j)).comp (cont_orbit x))).measurable

theorem leak_average (H : ∀ i,Normal (J i) B) (hn : 2<n) (hc : 0 ≤ c) (x : E) :
    ∫⁻ T,leak J B c (act T x) ∂avg E ≤ ENNReal.ofReal (2*c/((n:ℝ)-2)) := by
  let f := fun (j : ℕ) (T : Rot E) => gross J B c (reg j) (act T x)
  have h (j : ℕ) : Continuous (f j) := (gross_cont J B c (reg_pos j)).comp (cont_orbit x)
  let g := fun j T => ENNReal.ofReal (f j T)
  have hg (j : ℕ) : Measurable (g j) := (ENNReal.continuous_ofReal.comp (h j)).measurable
  have hm : Monotone g := by
    intro i j hij T
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (mass_nn _ _) (mass_pos _ _ (reg_pos _))
        (add_le_add le_rfl (reg_anti hij))) hc)
  change ∫⁻ T, ⨆ j, g j T ∂avg E ≤ _
  rw [lintegral_iSup hg hm]
  apply iSup_le
  intro j
  have hnn : 0 ≤ᵐ[avg E] f j := Eventually.of_forall fun T => gross_nn _ _ hc (reg_pos j) _
  exact (ofReal_integral_eq_lintegral_ofReal (average_int (h j)) hnn).ge.trans
    (ENNReal.ofReal_le_ofReal (gross_average H hn hc (reg_pos j) x))

end PL01.Family.Relative.OneQuery.Haar
