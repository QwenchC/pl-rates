import Papers.LWHermite
import Papers.GSStatement
/-! Paper II §12(ii). The only logarithms needed are on the open first
quadrant. In that interval the principal complex power in the upstream
Gelfond–Schneider theorem is the required exponential. -/
open Set Real
noncomputable section
namespace PL01.Family.RealSigns.Rates
variable {K t p l : ℝ}

lemma irrational_cast (hi : Irrational K) (m n : ℤ) : (K : ℂ) ≠ (m:ℂ)/n := by
  intro h
  apply hi.ne_rat ((m:ℚ)/n)
  apply Complex.ofReal_injective
  simpa using h

lemma power_exclusion (h : AngleNumber t) (ht : t∈Ioo 0 (π/2))
    (hk : IsAlgebraic ℚ K) (hi : Irrational K) : ¬AngleNumber (K*t) := by
  let z := (t:ℂ)*Complex.I
  have hz : z.im=t := by simp [z]
  have hlog : Complex.log (Complex.exp z)=z :=
    Complex.log_exp (by rw [hz];linarith only [ht.1,pi_pos])
      (by rw [hz];linarith only [ht.2,pi_pos])
  have hn : Complex.exp z ≠ 1 := by
    intro e
    rw [e,Complex.log_one] at hlog
    rw [← hlog,Complex.zero_im] at hz
    exact ht.1.ne hz
  have hw := Setup.gelfondSchneider (Complex.exp z) (K:ℂ) h.exp (alg_of_real hk)
    ⟨Complex.exp_ne_zero _,hn⟩ (irrational_cast hi)
  intro e
  apply hw
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero z),hlog,mul_comm z]
  simpa only [Complex.ofReal_mul,mul_assoc] using e.exp

/-- No hypothesis on transcendence of exponentials or powers remains. -/
theorem unconditional (H : Interior p l) (hp : IsAlgebraic ℚ p) (hl : IsAlgebraic ℚ l)
    (he : ¬Accept (param H).K) : Claim H := by
  have ha : Arithmetic (param H) :=
    ⟨alg_div hp (isAlgebraic_one.sub hp),alg_div hl.neg (isAlgebraic_one.sub hl)⟩
  by_contra h
  obtain ⟨u,hu,g,e|e⟩ := angle_obstruction H hp hl he h
  · exact g.no_flat hermite hu.1 e.2
  exact power_exclusion g hu ha.knum e.2.1 e.2.2

theorem transcendental_rate (H : Interior p l) (hp : IsAlgebraic ℚ p)
    (hl : IsAlgebraic ℚ l) (he : ¬Accept (param H).K) :
    (∀ h : ℝ, IsAlgebraic ℚ h → 1<h → h<1+boundary (param H) → Transcendental ℚ (rate p l h)) ∧
    Transcendental ℚ (bestStep p l) ∧ Transcendental ℚ (rate p l (bestStep p l)) :=
  unconditional H hp hl he
end PL01.Family.RealSigns.Rates
